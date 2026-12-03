# Independent referee report

The referee was an independent Gemini agent, not the one that found the graph. It received the note, the paper source and the Lean file.

| Item | Verdict |
|---|---|
| 1. Faithfulness | PASS. The paper defines W over unordered pairs of a connected graph, and the diameter is exact (max eccentricity). Θ(5,5,6) is simple and connected, has n = 15 in [6, 20] \ {11}, has diameter exactly 5, and W = 335 > 334, so it refutes the §1 conjecture. |
| 2. Theta | PASS. Rebuilt from scratch: Θ(5,5,6), the decoded graph6 string, and the Lean edge list are the same graph, with n = 15, 16 edges, diameter 5 and W = 335. |
| 3. Trees | PASS. The referee enumerated all 519 diameter-5 trees on 15 vertices by their structure (a central edge and two rooted trees of height 2). The maximum is 334, attained uniquely. It also reproduced the maxima 198, 238, 285, 334, 388 for n = 12..16 and the paper's value W = 197 for C₁₁ with one vertex duplicated. |
| 4. Lean | PASS. The file encodes the graph faithfully, and `converged` together with `D = distTab N` forces D = d_G. The argument for that step is given in the README; it is not formalised. |
| 5. Overclaim or gap | PASS, with two small wording fixes, both applied: (a) W is defined over unordered pairs of a connected graph; (b) the README states the fixpoint argument explicitly. |

**Overall verdict: ACCEPT WITH CORRECTIONS.** Both corrections are applied.
