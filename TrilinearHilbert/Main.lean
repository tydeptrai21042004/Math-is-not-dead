/-
Copyright (c) 2026 Đặng Bá Ty. All rights reserved.
Authors: Đặng Bá Ty
-/

import TrilinearHilbert.Classical.MaximalTheorems
import TrilinearHilbert.Section10.Parameters

/-!
# Theorem 1.1: the `L³` bound for the trilinear Hilbert transform

* `LengSahSawhney` (`Section04/Theorem4_7.lean`) — Theorem 4.7 of the paper, the quantitative inverse theorem for the Gowers norm `U³` of Leng, Sah and
  Sawhney.  It is a definition of a proposition, **not** an axiom, and it is the only hypothesis of the main theorem.
* `TrilinearHilbertBound` (`Statement/Theorem1_1.lean`) — the statement of Theorem 1.1: the estimate for Schwartz functions, and the unique bounded extension.
* **`main_theorem`** — Theorem 4.7 implies Theorem 1.1.
-/

namespace TrilinearHilbert.Manuscript

/-- **Theorem 1.1**, assuming only Theorem 4.7 (Leng–Sah–Sawhney). -/
theorem main_theorem (hLSS : LengSahSawhney) : TrilinearHilbertBound :=
  Sec10.theorem_1_1_classical hLSS Classic.scalar_input Classic.rdf_input

end TrilinearHilbert.Manuscript
