/-
Copyright (c) 2026 Sho Sonoda. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sho Sonoda
-/

-- 『実践 Lean 言語入門』第 8 章　高校数学を証明する
-- 本書に掲載したコードです．
-- `sorry` は演習問題で読者が埋める箇所です．
-- 解答例は LeanBook/answers/ にあります．

-- ## 8.1　対応表

import Mathlib
set_option linter.missingDocs false

namespace Chapter08

open Real

-- ## 8.2　式の計算と因数分解

-- ### 恒等式

example (a b : ℝ) : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by
  ring

example (x : ℝ) : x ^ 2 - 5 * x + 6 = (x - 2) * (x - 3) := by
  ring

example (x : ℝ) : x ^ 3 - 1 = (x - 1) * (x ^ 2 + x + 1) := by
  ring

-- ### 条件のある等式

example (a b : ℝ) (h : a + b = 1) : a ^ 2 + b ^ 2 = 1 - 2 * a * b := by
  have hb : b = 1 - a := by linarith
  rw [hb]
  ring

example (a b : ℝ) (h : a + b = 1) : a ^ 2 + b ^ 2 = 1 - 2 * a * b := by
  linear_combination (a + b + 1) * h

-- ## 8.3　方程式を解く

-- ### 「解く」とは同値を示すこと

example (x : ℝ) : 2 * x + 3 = 7 ↔ x = 2 := by
  constructor
  · intro h
    linarith
  · intro h
    rw [h]
    norm_num

example (x y : ℝ) : (x + y = 5 ∧ x - y = 1) ↔ (x = 3 ∧ y = 2) := by
  constructor
  · rintro ⟨h₁, h₂⟩
    constructor <;> linarith
  · rintro ⟨rfl, rfl⟩
    constructor <;> norm_num

-- ### 二次方程式を因数分解で解く

example (x : ℝ) : x ^ 2 - 5 * x + 6 = 0 ↔ x = 2 ∨ x = 3 := by
  have h : x ^ 2 - 5 * x + 6 = (x - 2) * (x - 3) := by ring
  rw [h, mul_eq_zero, sub_eq_zero, sub_eq_zero]

-- ### 解の公式

/-- info: @quadratic_eq_zero_iff : ∀ {K : Type u_1} [inst : Field K] [NeZero 2] {a b c : K},
  a ≠ 0 →
    ∀ {s : K},
      discrim a b c = s * s → ∀ (x : K), a * (x * x) + b * x + c = 0 ↔ x = (-b + s) / (2 * a) ∨ x = (-b - s) / (2 * a) -/
#guard_msgs in
#check @quadratic_eq_zero_iff

example (x : ℝ) : x ^ 2 + 1 ≠ 0 := by
  positivity

-- ## 8.4　不等式

-- ### 2 乗は非負である

example (a b : ℝ) : a * b ≤ (a ^ 2 + b ^ 2) / 2 := by
  nlinarith [sq_nonneg (a - b)]

-- ### 平方完成と最小値

example : IsLeast (Set.range fun x : ℝ => x ^ 2 - 4 * x + 5) 1 := by
  constructor
  · exact ⟨2, by norm_num⟩
  · rintro y ⟨x, rfl⟩
    dsimp only
    nlinarith [sq_nonneg (x - 2)]

-- ### 絶対値を含む不等式

example (x : ℝ) : |x - 1| < 2 ↔ -1 < x ∧ x < 3 := by
  rw [abs_lt]
  constructor
  · rintro ⟨h₁, h₂⟩
    constructor <;> linarith
  · rintro ⟨h₁, h₂⟩
    constructor <;> linarith

-- ## 8.5　数学的帰納法

-- ### 和の公式

example (n : ℕ) : ∑ i ∈ Finset.range (n + 1), (i : ℚ) = n * (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

example (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), (i : ℚ) ^ 2 = n * (n + 1) * (2 * n + 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

-- ### 不等式と整除

example (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ]
    omega

example (n : ℕ) : 3 ∣ n ^ 3 + 2 * n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    use k + n ^ 2 + n + 1
    linear_combination hk

-- ## 8.6　整数の性質

-- ### 偶数と奇数

example : Even (6 : ℤ) := by
  decide

example (n : ℤ) : Even n ∨ Odd n :=
  Int.even_or_odd n

example (n : ℤ) : n ^ 2 % 4 = 0 ∨ n ^ 2 % 4 = 1 := by
  rcases Int.even_or_odd' n with ⟨k, rfl | rfl⟩
  · left
    ring_nf
    omega
  · right
    ring_nf
    omega

-- ### 具体的な数の計算

example : Nat.gcd 12 18 = 6 := by
  decide

example : 17 % 5 = 2 := by
  norm_num

example : Nat.Prime 97 := by
  norm_num

-- ### 合同式

example (a b : ℤ) (h : a ≡ b [ZMOD 3]) : a ^ 2 ≡ b ^ 2 [ZMOD 3] :=
  h.pow 2

-- ## 8.7　背理法

-- ### 素数は無限に存在する

/-- info: Nat.exists_infinite_primes (n : ℕ) : ∃ p, n ≤ p ∧ Nat.Prime p -/
#guard_msgs in
#check Nat.exists_infinite_primes

-- ### $\sqrt{2}$ は無理数である

theorem two_dvd_of_two_dvd_sq {m : ℕ} (h : 2 ∣ m ^ 2) : 2 ∣ m := by
  rw [pow_two, Nat.prime_two.dvd_mul] at h
  rcases h with h | h <;> exact h

theorem sq_ne_two_mul_sq {m n : ℕ} (hmn : m.Coprime n) : m ^ 2 ≠ 2 * n ^ 2 := by
  intro h
  -- m は偶数である
  have hm : 2 ∣ m := by
    apply two_dvd_of_two_dvd_sq
    rw [h]
    exact dvd_mul_right 2 (n ^ 2)
  -- m = 2 * k とおく
  obtain ⟨k, rfl⟩ := hm
  -- 2 * k ^ 2 = n ^ 2 である
  have h' : 2 * k ^ 2 = n ^ 2 := by
    have : 2 * (2 * k ^ 2) = 2 * n ^ 2 := by
      rw [← h]
      ring
    omega
  -- n も偶数である
  have hn : 2 ∣ n := by
    apply two_dvd_of_two_dvd_sq
    rw [← h']
    exact dvd_mul_right 2 (k ^ 2)
  -- 2 は m と n の最大公約数を割り切る
  have h2 : 2 ∣ Nat.gcd (2 * k) n := Nat.dvd_gcd (dvd_mul_right 2 k) hn
  -- 最大公約数は 1 なので，矛盾する
  rw [hmn] at h2
  norm_num at h2

-- ### Mathlib の定理との関係

/-- info: irrational_sqrt_two : Irrational √2 -/
#guard_msgs in
#check irrational_sqrt_two

-- ## 8.8　三角関数

-- ### 加法定理

/-- info: Real.sin_add (x y : ℝ) : sin (x + y) = sin x * cos y + cos x * sin y -/
#guard_msgs in
#check Real.sin_add
/-- info: Real.cos_add (x y : ℝ) : cos (x + y) = cos x * cos y - sin x * sin y -/
#guard_msgs in
#check Real.cos_add
/-- info: Real.sin_sq_add_cos_sq (x : ℝ) : sin x ^ 2 + cos x ^ 2 = 1 -/
#guard_msgs in
#check Real.sin_sq_add_cos_sq

-- ### 公式を導く

example (x : ℝ) : sin (2 * x) = 2 * sin x * cos x := by
  rw [two_mul, sin_add]
  ring

example (x : ℝ) : cos (2 * x) = 1 - 2 * sin x ^ 2 := by
  rw [two_mul, cos_add]
  have h := sin_sq_add_cos_sq x
  linarith

example (x : ℝ) : sin (3 * x) = 3 * sin x - 4 * sin x ^ 3 := by
  have h3 : (3 : ℝ) * x = 2 * x + x := by ring
  rw [h3, sin_add, sin_two_mul, cos_two_mul]
  have hc : cos x ^ 2 = 1 - sin x ^ 2 := by
    have h := sin_sq_add_cos_sq x
    linarith
  linear_combination (2 * sin x + 2 * sin x) * hc

-- ### 特殊角の値

example : sin (π / 6) = 1 / 2 :=
  Real.sin_pi_div_six

example : cos (π / 3) = 1 / 2 :=
  Real.cos_pi_div_three

example : sin π = 0 :=
  Real.sin_pi

-- ## 8.9　微分と積分の計算

-- ### 導関数の計算

example (x : ℝ) : deriv (fun x => x ^ 3 + x ^ 2) x = 3 * x ^ 2 + 2 * x := by
  simp

example (x : ℝ) : deriv (fun x => sin x * exp x) x = cos x * exp x + sin x * exp x := by
  simp

example (x : ℝ) : deriv (fun x => sin (x ^ 2)) x = cos (x ^ 2) * (2 * x) := by
  simp

example : deriv sin = cos :=
  Real.deriv_sin

/-- info: @deriv_fun_add : ∀ {𝕜 : Type u_1} [inst : NontriviallyNormedField 𝕜] {F : Type u_2} [inst_1 : NormedAddCommGroup F]
  [inst_2 : NormedSpace 𝕜 F] {f g : 𝕜 → F} {x : 𝕜},
  DifferentiableAt 𝕜 f x → DifferentiableAt 𝕜 g x → deriv (fun y ↦ f y + g y) x = deriv f x + deriv g x -/
#guard_msgs in
#check @deriv_fun_add

example (x : ℝ) : deriv (fun x => x ^ 3 + 2 * x) x = 3 * x ^ 2 + 2 := by
  rw [deriv_fun_add (by fun_prop) (by fun_prop)]
  simp

-- ### 定積分の計算

/-- info: @integral_pow : ∀ {a b : ℝ} (n : ℕ), ∫ (x : ℝ) in a..b, x ^ n = (b ^ (n + 1) - a ^ (n + 1)) / (↑n + 1) -/
#guard_msgs in
#check @integral_pow
/-- info: @integral_sin : ∀ {a b : ℝ}, ∫ (x : ℝ) in a..b, sin x = cos a - cos b -/
#guard_msgs in
#check @integral_sin

example : ∫ x in (0 : ℝ)..1, x ^ 2 = 1 / 3 := by
  rw [integral_pow]
  norm_num

example : ∫ x in (0 : ℝ)..π, sin x = 2 := by
  rw [integral_sin]
  simp
  norm_num

-- ## 8.10　例題：相加平均と相乗平均の不等式

-- ### 補題を探す

/-- info: @sqrt_le_sqrt : ∀ {x y : ℝ}, x ≤ y → √x ≤ √y -/
#guard_msgs in
#check @Real.sqrt_le_sqrt
/-- info: @sqrt_sq : ∀ {x : ℝ}, 0 ≤ x → √(x ^ 2) = x -/
#guard_msgs in
#check @Real.sqrt_sq

-- ### 証明を書く

theorem am_gm (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : √(a * b) ≤ (a + b) / 2 := by
  have h : a * b ≤ ((a + b) / 2) ^ 2 := by
    nlinarith [sq_nonneg (a - b)]
  calc √(a * b)
      ≤ √(((a + b) / 2) ^ 2) := Real.sqrt_le_sqrt h
    _ = (a + b) / 2 := Real.sqrt_sq (by positivity)

-- ## 演習問題

example (x : ℝ) : x ^ 2 + x - 6 = 0 ↔ x = 2 ∨ x = -3 := by
  sorry

example (a b : ℝ) (h₁ : a + b = 3) (h₂ : a * b = 1) : a ^ 2 + b ^ 2 = 7 := by
  sorry

example : IsGreatest (Set.range fun x : ℝ => -x ^ 2 + 6 * x - 5) 4 := by
  sorry

example (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), (i : ℚ) ^ 3 = (n * (n + 1) / 2) ^ 2 := by
  sorry

example (n : ℕ) (hn : 4 ≤ n) : n ^ 2 ≤ 2 ^ n := by
  sorry

example (n : ℤ) : n ^ 2 % 3 = 0 ∨ n ^ 2 % 3 = 1 := by
  sorry

example (x : ℝ) : cos (3 * x) = 4 * cos x ^ 3 - 3 * cos x := by
  sorry

example : ∫ x in (0 : ℝ)..2, x ^ 3 = 4 := by
  sorry

end Chapter08
