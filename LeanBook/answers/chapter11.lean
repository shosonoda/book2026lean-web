/-
Copyright (c) 2026 Sho Sonoda. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sho Sonoda
-/
/-
# 第 11 章　演習問題の解答

第 11 章「微分積分」の演習問題の解答例です．

**演習 11.1**　$-1 \le \cos n \le 1$ なので，$-\dfrac{1}{n} \le \dfrac{\cos n}{n} \le \dfrac{1}{n}$ です．
両側の列は 0 に収束します．
-/
import LeanBook.practice.chapter11

namespace Chapter11.Answers

open Filter Topology Real

example : Tendsto (fun n : ℕ => cos n / n) atTop (𝓝 0) := by
  have hup : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hlow : Tendsto (fun n : ℕ => -(1 / (n : ℝ))) atTop (𝓝 0) := by
    simpa using hup.neg
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hup
  · intro n
    have h : -1 ≤ cos n := neg_one_le_cos n
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    calc -(1 / (n : ℝ)) = -1 / n := by ring
      _ ≤ cos n / n := div_le_div_of_nonneg_right h hn
  · intro n
    have h : cos n ≤ 1 := cos_le_one n
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    exact div_le_div_of_nonneg_right h hn

/-
$n = 0$ のとき，3 つの式はどれも便宜上の値 0 です．
不等式は $n = 0$ でも成り立つので，場合分けは要りません．

**演習 11.2**　公比 $1/3$ の等比級数の和は $(1 - 1/3)^{-1} = 3/2$ です．
-/

example : HasSum (fun n : ℕ => (1 / 3 : ℝ) ^ n) (3 / 2) := by
  have h := hasSum_geometric_of_lt_one (r := 1 / 3) (by norm_num) (by norm_num)
  convert h using 1
  norm_num

/-
**演習 11.3**　$f(x) = x^5 + x$ とおくと，$f(0) = 0$，$f(1) = 2$ です．
$1$ は $f(0)$ と $f(1)$ の間にあるので，中間値の定理が使えます．
-/

example : ∃ x ∈ Set.Icc (0 : ℝ) 1, x ^ 5 + x = 1 := by
  have hf : ContinuousOn (fun x : ℝ => x ^ 5 + x) (Set.Icc 0 1) := by fun_prop
  have h := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hf
  have h1 : (1 : ℝ) ∈ Set.Icc ((0 : ℝ) ^ 5 + 0) (1 ^ 5 + 1) := by
    constructor <;> norm_num
  obtain ⟨x, hx, hx1⟩ := h h1
  exact ⟨x, hx, hx1⟩

/-
**演習 11.4**　恒等関数の微分係数は 1，指数関数の微分係数は指数関数です．
積の微分の公式から，微分係数は $1 \cdot e^x + x \cdot e^x$ です．
`convert h using 1` で，求める式との食い違いを新しいゴールにします．
-/

example (x : ℝ) : HasDerivAt (fun x : ℝ => x * exp x) (exp x + x * exp x) x := by
  have h := (hasDerivAt_id' x).mul (Real.hasDerivAt_exp x)
  convert h using 1
  ring

/-
**演習 11.5**　$3x^2$ の原始関数は $x^3$ です．
-/

example : ∫ x in (0 : ℝ)..2, 3 * x ^ 2 = 8 := by
  have h : ∀ x ∈ Set.uIcc (0 : ℝ) 2, HasDerivAt (fun x => x ^ 3) (3 * x ^ 2) x := by
    intro x _
    simpa using hasDerivAt_pow 3 x
  have hint : IntervalIntegrable (fun x : ℝ => 3 * x ^ 2) MeasureTheory.volume 0 2 :=
    Continuous.intervalIntegrable (by fun_prop) 0 2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h hint]
  norm_num

/-
**演習 11.6**　`exists_deriv_eq_zero` に，$0 < 1$，区間の上での連続性，端点での値が等しいことを渡します．
-/

example (f : ℝ → ℝ) (hf : Continuous f) (h : f 0 = f 1) :
    ∃ c ∈ Set.Ioo (0 : ℝ) 1, deriv f c = 0 :=
  exists_deriv_eq_zero (by norm_num) hf.continuousOn h

/-
**演習 11.7**　`f` が点 `c` で微分可能でないとき，`deriv f c` は便宜上の値 0 です．
したがって，結論の `deriv f c = 0` は，「`c` で微分可能で微分係数が 0 である」か「`c` で微分可能でない」かのどちらかを意味します．
たとえば $f(x) = |x - 1/2|$ は，$f(0) = f(1)$ を満たします．
この関数については，$c = 1/2$ が結論を満たしますが，$f$ は $1/2$ で微分可能ではありません．

教科書の Rolle の定理と同じ内容にするには，開区間での微分可能性を仮定に加え，結論を `HasDerivAt` で述べます．
-/

example (f : ℝ → ℝ) (hf : Continuous f) (hf' : DifferentiableOn ℝ f (Set.Ioo 0 1))
    (h : f 0 = f 1) :
    ∃ c ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f 0 c := by
  obtain ⟨c, hc, hc0⟩ := exists_deriv_eq_zero (by norm_num : (0 : ℝ) < 1) hf.continuousOn h
  refine ⟨c, hc, ?_⟩
  have hd : DifferentiableAt ℝ f c := (hf' c hc).differentiableAt (Ioo_mem_nhds hc.1 hc.2)
  rw [← hc0]
  exact hd.hasDerivAt

/-
**演習 11.8**　`abs_sub_le_of_deriv_le` を，$f = \sin$，$M = 1$ として使います．
-/

example (a b : ℝ) (hab : a < b) : |sin b - sin a| ≤ b - a := by
  have hM : ∀ x, |deriv sin x| ≤ 1 := by
    intro x
    rw [Real.deriv_sin]
    exact abs_cos_le_one x
  have h := abs_sub_le_of_deriv_le sin Real.differentiable_sin 1 hM a b hab
  linarith

end Chapter11.Answers
