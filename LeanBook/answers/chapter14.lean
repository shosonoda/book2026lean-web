/-
Copyright (c) 2026 Sho Sonoda. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sho Sonoda
-/
/-
# 第 14 章　演習問題の解答

第 14 章「確率」の演習問題の解答例です．

**演習 14.1**　$A \cap B \subseteq A$ なので，測度の単調性から従います．
-/
import LeanBook.practice.chapter14

namespace Chapter14.Answers

open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

example (A B : Set Ω) : P (A ∩ B) ≤ P A :=
  measure_mono Set.inter_subset_left

/-
**演習 14.2**　`integral_add` には，2 つの関数 `fun ω => 2 * X ω` と `fun ω => 3 * Y ω` が可積分であることを渡します．
-/

example (X Y : Ω → ℝ) (hX : Integrable X P) (hY : Integrable Y P) :
    P[fun ω => 2 * X ω + 3 * Y ω] = 2 * P[X] + 3 * P[Y] := by
  rw [integral_add (hX.const_mul 2) (hY.const_mul 3), integral_const_mul, integral_const_mul]

/-
**演習 14.3**　Chebyshev の不等式を $c = 2$ として使います．
期待値が 0，分散が 1 なので，右辺は $1 / 2^2 = 1/4$ です．
-/

example [IsProbabilityMeasure P] (X : Ω → ℝ) (hX : MemLp X 2 P)
    (hm : P[X] = 0) (hv : Var[X; P] = 1) :
    P {ω | 2 ≤ |X ω|} ≤ ENNReal.ofReal (1 / 4) := by
  have h := meas_ge_le_variance_div_sq hX (c := 2) (by norm_num)
  rw [hm, hv] at h
  norm_num at h
  exact h

/-
**演習 14.4**　`hindep` が使われているのは，`have hsum` の行だけです．
`IndepFun.variance_sum` の 2 番目の引数 `fun i _ j _ hij => hindep hij` として渡されています．
仮定 `hindep` を主張から取り除くと，この行で，`hindep` という名前が見つからないというエラーになります．
独立性なしでは，和の分散は分散の和に等しくなりません．
したがって，`hsum` を別の方法で証明することもできません．

**演習 14.5**　`weak_law` を $n = 100$，$\varepsilon = 1$，$v = 1$ として使います．
右辺は $1 / (100 \cdot 1^2) = 1/100$ です．
-/

variable {X : ℕ → Ω → ℝ} {m : ℝ}

example [IsProbabilityMeasure P] (hX : ∀ i, MemLp (X i) 2 P)
    (hindep : Pairwise fun i j => X i ⟂ᵢ[P] X j)
    (hm : ∀ i, P[X i] = m) (hv : ∀ i, Var[X i; P] = 1) :
    P {ω | 1 ≤ |sampleMean X 100 ω - m|} ≤ ENNReal.ofReal (1 / 100) := by
  have h := weak_law hX hindep hm hv (n := 100) (by norm_num) (ε := 1) (by norm_num)
  norm_num at h
  exact h

/-
**演習 14.6**　仮定を比べます．

- 独立性は，どちらも「どの 2 つも独立である」ことを仮定しています．
- `strong_law_ae` は同分布を仮定します．`weak_law_tendsto` は同分布を仮定せず，期待値と分散が共通であることだけを仮定します．
- `strong_law_ae` は可積分性だけを仮定します．`weak_law_tendsto` は 2 乗可積分性を仮定します．

仮定は，一方が他方より強いとは言えません．
同分布については `strong_law_ae` のほうが強い仮定を置き，可積分性については `weak_law_tendsto` のほうが強い仮定を置いています．

結論は `strong_law_ae` のほうが強くなっています．
`strong_law_ae` の結論は，ほとんどすべての `ω` について標本平均が収束することです．
`weak_law_tendsto` の結論は，標本平均が期待値から $\varepsilon$ 以上離れる確率が 0 に収束することです．
有限な測度のもとでは，前者から後者が従います．
-/

end Chapter14.Answers
