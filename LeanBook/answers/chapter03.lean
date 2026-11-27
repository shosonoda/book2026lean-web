/-
Copyright (c) 2026 Sho Sonoda. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sho Sonoda
-/
/-
# 第 3 章　演習問題の解答

第 3 章「タクティクを用いた証明」の演習問題の解答例です．

**演習 3.1**　仮定 `h` でゴールの `a` を書き換えると，ゴールは `b + c - c = b` になります．
これは可換環の等式なので，`ring` で示せます．
-/
import LeanBook.basic.chapter03

namespace Chapter03.Answers

example (a b c : ℝ) (h : a = b + c) : a - c = b := by
  rw [h]
  ring

/-
**演習 3.2**　3 つの仮定を，`calc` で順につなぎます．
-/

example (a b c d : ℝ) (h₁ : a ≤ b) (h₂ : b = c) (h₃ : c < d) : a < d := by
  calc a ≤ b := h₁
    _ = c := h₂
    _ < d := h₃

/-
**演習 3.3**　$(a - b)^2 \ge 0$ を展開すると，$a^2 - 2ab + b^2 \ge 0$ です．
この不等式は $ab$ について一次なので，あとは `linarith` に任せられます．
-/

example (a b : ℝ) : a * b ≤ (a ^ 2 + b ^ 2) / 2 := by
  have h : 0 ≤ (a - b) ^ 2 := sq_nonneg (a - b)
  have h' : (a - b) ^ 2 = a ^ 2 - 2 * (a * b) + b ^ 2 := by ring
  rw [h'] at h
  linarith

/-
**演習 3.4**　`f` の下界 `a` と `g` の下界 `b` を取り出します．
和の下界として `a + b` を与えます．
-/

example (f g : ℝ → ℝ) (hf : ∃ a, FnLb f a) (hg : ∃ b, FnLb g b) :
    ∃ c, FnLb (fun x => f x + g x) c := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  use a + b
  intro x
  exact add_le_add (ha x) (hb x)

/-
**演習 3.5**　`x` の符号で場合分けします．
$0 \le x$ の場合，$|x| = x$ なので，示すことは $-x \le x$ です．
$x < 0$ の場合，$|x| = -x$ なので，示すことは $-x \le -x$ です．
`rw` は書き換えの後で `rfl` を試すので，2 つ目の場合は書き換えだけで証明が終わります．
-/

example (x : ℝ) : -x ≤ |x| := by
  rcases le_or_gt 0 x with h | h
  · rw [abs_of_nonneg h]
    linarith
  · rw [abs_of_neg h]

/-
**演習 3.6**　`n` についての帰納法を使います．
`Finset.sum_range_succ` で和の最後の項を切り離し，帰納法の仮定で書き換えます．
残るのは多項式の等式です．
-/

example (n : ℕ) : ∑ i ∈ Finset.range (n + 1), (2 * i + 1) = (n + 1) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-
**演習 3.7**　$c = 0$ の場合，数列は定数列 $0$ になります．
$c \ne 0$ の場合，$\varepsilon / |c|$ に対して仮定を使います．
$|c s_n - c a| = |c| \, |s_n - a| < |c| \cdot \varepsilon / |c| = \varepsilon$ です．
-/

theorem convergesTo_const_mul {s : ℕ → ℝ} {a : ℝ} (c : ℝ) (hs : ConvergesTo s a) :
    ConvergesTo (fun n => c * s n) (c * a) := by
  rcases eq_or_ne c 0 with hc | hc
  · -- c = 0 の場合
    intro ε hε
    use 0
    intro n _
    simpa [hc] using hε
  · -- c ≠ 0 の場合
    intro ε hε
    have hc' : 0 < |c| := abs_pos.mpr hc
    obtain ⟨N, hN⟩ := hs (ε / |c|) (div_pos hε hc')
    use N
    intro n hn
    have h : |s n - a| < ε / |c| := hN n hn
    calc |c * s n - c * a| = |c| * |s n - a| := by rw [← mul_sub, abs_mul]
      _ < |c| * (ε / |c|) := mul_lt_mul_of_pos_left h hc'
      _ = ε := by field_simp

/-
**演習 3.8**　紙の上の証明の例を示します．

> $\varepsilon > 0$ を任意に取る．
> $s_n \to a$ なので，ある $N_1$ があって，$n \ge N_1$ ならば $|s_n - a| < \varepsilon / 2$ である．
> $t_n \to b$ なので，ある $N_2$ があって，$n \ge N_2$ ならば $|t_n - b| < \varepsilon / 2$ である．
> $N = \max(N_1, N_2)$ とおく．
> $n \ge N$ ならば，三角不等式により
> $|(s_n + t_n) - (a + b)| \le |s_n - a| + |t_n - b| < \varepsilon / 2 + \varepsilon / 2 = \varepsilon$ である．

Lean の証明では，「$\varepsilon > 0$ を任意に取る」が `intro ε hε` に，「ある $N_1$ があって」が `obtain` に，「$N = \max(N_1, N_2)$ とおく」が `use max N₁ N₂` に，最後の不等式の連鎖が `calc` に対応します．
-/

end Chapter03.Answers
