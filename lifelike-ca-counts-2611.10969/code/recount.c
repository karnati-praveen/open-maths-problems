/* Independent recount of the still-life (psi), oscillator (omega) and spaceship (phi)
   enumeration of arXiv:2611.10969v1, Sec. 2.5, over all 2^18 life-like rules B/S.

   Protocol, as stated in the paper:
   - seeds: the 85 D4 orbit representatives of nonempty 3x3 patterns;
   - quiescent zero background, Tmax = 16;
   - halt on extinction, when the bounding box exceeds 9x9, or at t = Tmax;
   - at the first t where the live set is a translate of the seed: offset 0 and t = 1
     is a still life; offset 0 and 2 <= t <= 16 is an oscillator; nonzero offset is a
     spaceship.
   Rules with 0 in B: every empty cell is born at t = 1, so the bounding box is
   unbounded and the seed is not classified.

   Build: gcc -O2 -o recount recount.c
   Run:   ./recount out.csv   (writes B_mask,S_mask,psi,omega,phi; bit i of B_mask = i in B)
   Prints the totals. Runs in about 20 s. */
#include <stdio.h>
#include <string.h>
#define N 64
static int seeds[85][9][2], seedn[85], nseeds = 0;

static int canon(int bits) { /* minimum over D4 of the normalised 3x3 bitmask */
  int best = 1 << 30;
  for (int f = 0; f < 8; f++) {
    int m = 0, cx[9], cy[9], k = 0, mx = 9, my = 9;
    for (int i = 0; i < 9; i++) if (bits >> i & 1) {
      int a = i % 3 - 1, b = i / 3 - 1;
      for (int r = 0; r < f % 4; r++) { int t = a; a = -b; b = t; }
      if (f >= 4) a = -a;
      cx[k] = a; cy[k] = b; k++;
      if (a < mx) mx = a;
      if (b < my) my = b;
    }
    for (int j = 0; j < k; j++) m |= 1 << ((cy[j] - my) * 3 + (cx[j] - mx));
    if (m < best) best = m;
  }
  return best;
}

static unsigned char g[2][N][N];

int main(int argc, char **argv) {
  static int seen[512];
  for (int bits = 1; bits < 512; bits++) {
    int c = canon(bits);
    if (!seen[c]) {
      seen[c] = 1; int k = 0;
      for (int i = 0; i < 9; i++) if (bits >> i & 1) { seeds[nseeds][k][0] = i % 3; seeds[nseeds][k][1] = i / 3; k++; }
      seedn[nseeds++] = k;
    }
  }
  if (nseeds != 85) { fprintf(stderr, "expected 85 seeds, got %d\n", nseeds); return 1; }
  FILE *fo = argc > 1 ? fopen(argv[1], "w") : NULL;
  if (fo) fprintf(fo, "B_mask,S_mask,psi,omega,phi\n");
  long npsi = 0, nom = 0, nph = 0, nphom = 0;
  int bpsi[512] = {0}, bom[512] = {0}, bph[512] = {0};
  for (int B = 0; B < 512; B++) for (int S = 0; S < 512; S++) {
    int psi = 0, om = 0, ph = 0;
    if (!(B & 1)) for (int s = 0; s < nseeds; s++) {
      memset(g, 0, sizeof g);
      int cur = 0, x0 = 30, x1 = 32, y0 = 30, y1 = 32, sminx = 9, sminy = 9;
      for (int k = 0; k < seedn[s]; k++) {
        g[0][30 + seeds[s][k][1]][30 + seeds[s][k][0]] = 1;
        if (seeds[s][k][0] < sminx) sminx = seeds[s][k][0];
        if (seeds[s][k][1] < sminy) sminy = seeds[s][k][1];
      }
      for (int t = 1; t <= 16; t++) {
        int nx0 = N, nx1 = -1, ny0 = N, ny1 = -1, pop = 0, nxt = cur ^ 1;
        for (int y = y0 - 1; y <= y1 + 1; y++) for (int x = x0 - 1; x <= x1 + 1; x++) {
          int c = g[cur][y-1][x-1] + g[cur][y-1][x] + g[cur][y-1][x+1] + g[cur][y][x-1]
                + g[cur][y][x+1] + g[cur][y+1][x-1] + g[cur][y+1][x] + g[cur][y+1][x+1];
          int v = g[cur][y][x] ? (S >> c & 1) : (B >> c & 1);
          g[nxt][y][x] = v;
          if (v) { pop++; if (x < nx0) nx0 = x; if (x > nx1) nx1 = x; if (y < ny0) ny0 = y; if (y > ny1) ny1 = y; }
        }
        memset(g[cur], 0, sizeof g[cur]); cur = nxt;
        if (!pop) break;                                    /* extinction */
        if (nx1 - nx0 + 1 > 9 || ny1 - ny0 + 1 > 9) break;  /* escape */
        x0 = nx0; x1 = nx1; y0 = ny0; y1 = ny1;
        if (pop == seedn[s]) {                              /* translate of the seed? */
          int dx = nx0 - (30 + sminx), dy = ny0 - (30 + sminy), ok = 1;
          for (int k = 0; k < seedn[s] && ok; k++)
            if (!g[cur][30 + seeds[s][k][1] + dy][30 + seeds[s][k][0] + dx]) ok = 0;
          if (ok) {
            if (dx == 0 && dy == 0) { if (t == 1) psi++; else om++; } else ph++;
            break;
          }
        }
      }
    }
    if (fo) fprintf(fo, "%d,%d,%d,%d,%d\n", B, S, psi, om, ph);
    if (psi) { npsi++; bpsi[B] = 1; }
    if (om) { nom++; bom[B] = 1; }
    if (ph) { nph++; bph[B] = 1; }
    if (ph && om) nphom++;
  }
  int a = 0, b = 0, c = 0;
  for (int B = 0; B < 512; B++) { a += bpsi[B]; b += bom[B]; c += bph[B]; }
  printf("psi>0: %ld rules, %d birth sets\nomega>0: %ld rules, %d birth sets\n"
         "phi>0: %ld rules, %d birth sets\nphi>0 and omega>0: %ld rules\n", npsi, a, nom, b, nph, c, nphom);
  if (fo) fclose(fo);
  return 0;
}
