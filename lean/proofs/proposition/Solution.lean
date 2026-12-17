import Target

/-
The powers-of-two moment argument is due to Stella Jiahui Li,
A Note on Multiset Reconstruction from Pairwise Products and Total Sum,
Integers 26 (2026), A16, Theorem 1, https://doi.org/10.5281/zenodo.18304958.
Here the same moments recover each part successively from the largest down.
Original Lean formalization by Codex, licensed CC BY 4.0.
-/

private def moment (r : ℕ) (parts : List ℕ) : ℕ :=
  (parts.map (· ^ r)).sum

private def pairMoment (r : ℕ) (parts : List ℕ) : ℕ :=
  ((ballantineElementaryImage 2 parts).map (· ^ r)).sum

private theorem image_one (parts : List ℕ) :
    ballantineElementaryImage 1 parts = (parts : Multiset ℕ) := by
  induction parts with
  | nil => rfl
  | cons a xs ih =>
    calc
      ballantineElementaryImage 1 (a :: xs) = a ::ₘ ballantineElementaryImage 1 xs := by
        have hzero : ballantineElementaryImage 0 xs = {1} := by cases xs <;> rfl
        calc
          ballantineElementaryImage 1 (a :: xs) =
              (ballantineElementaryImage 0 xs).map (a * ·) +
                ballantineElementaryImage 1 xs := rfl
          _ = _ := by simp [hzero, Multiset.singleton_add]
      _ = _ := by rw [ih]; rfl

private theorem image_two_cons (a : ℕ) (xs : List ℕ) :
    ballantineElementaryImage 2 (a :: xs) =
      (xs : Multiset ℕ).map (a * ·) + ballantineElementaryImage 2 xs := by
  rw [← image_one xs]
  rfl

private theorem moment_mul (r a : ℕ) (xs : List ℕ) :
    ((xs.map (a * ·)).map (· ^ r)).sum = a ^ r * moment r xs := by
  induction xs with
  | nil => simp [moment]
  | cons b xs ih =>
    simp only [List.map_cons, List.sum_cons, moment, mul_pow, mul_add] at *
    rw [ih]

private theorem pairMoment_cons (r a : ℕ) (xs : List ℕ) :
    pairMoment r (a :: xs) = a ^ r * moment r xs + pairMoment r xs := by
  rw [pairMoment, image_two_cons, Multiset.map_add, Multiset.sum_add]
  exact congrArg (· + pairMoment r xs) (moment_mul r a xs)

private theorem moment_cons (r a : ℕ) (xs : List ℕ) :
    moment r (a :: xs) = a ^ r + moment r xs := rfl

private theorem moment_square (r : ℕ) (xs : List ℕ) :
    moment r xs ^ 2 = moment (2 * r) xs + 2 * pairMoment r xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [moment_cons, moment_cons, pairMoment_cons, two_mul r, pow_add]
    calc
      (a ^ r + moment r xs) ^ 2 =
          a ^ r * a ^ r + 2 * (a ^ r * moment r xs) + moment r xs ^ 2 := by ring
      _ = _ := by rw [ih]; ring_nf

private theorem moment_one (xs : List ℕ) : moment 1 xs = xs.sum := by
  simp [moment]

private theorem ballantine_iterated_square_moments {xs ys : List ℕ}
    (hs : xs.sum = ys.sum) (hp : ballantineElementaryImage 2 xs = ballantineElementaryImage 2 ys) :
    ∀ j : ℕ, moment (2 ^ j) xs = moment (2 ^ j) ys := by
  intro j
  induction j with
  | zero => simpa only [pow_zero, moment_one] using hs
  | succ j ih =>
    have hi (r : ℕ) : pairMoment r xs = pairMoment r ys :=
      congrArg (fun ms : Multiset ℕ => (ms.map (· ^ r)).sum) hp
    have hx := moment_square (2 ^ j) xs
    have hy := moment_square (2 ^ j) ys
    rw [pow_succ']
    rw [ih, hi (2 ^ j)] at hx
    omega


private theorem moment_le (r a : ℕ) (xs : List ℕ) (h : ∀ x ∈ xs, x ≤ a) :
    moment r xs ≤ xs.length * a ^ r := by
  induction xs with
  | nil => simp [moment]
  | cons b xs ih =>
    rw [moment_cons, List.length_cons, Nat.add_mul, one_mul]
    exact (Nat.add_le_add (Nat.pow_le_pow_left (h b (by simp)) r)
      (ih (fun x hx => h x (by simp [hx])))).trans_eq (Nat.add_comm _ _)

private theorem eventually_dominated {a b : ℕ} (hab : a < b) (length : ℕ) :
    ∃ j : ℕ, length * a ^ (2 ^ j) < b ^ (2 ^ j) := by
  let ratio : ℝ := (a : ℝ) / (b : ℝ)
  have hb : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hab)
  have ratioLt : ratio < 1 := (div_lt_one hb).mpr (by exact_mod_cast hab)
  have ratioNonneg : 0 ≤ ratio := by dsimp [ratio]; positivity
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one
    (show (0 : ℝ) < 1 / ((length : ℝ) + 1) by positivity) ratioLt
  have mono : ratio ^ (2 ^ j) ≤ ratio ^ j :=
    pow_le_pow_of_le_one ratioNonneg ratioLt.le (Nat.lt_two_pow_self (n := j)).le
  have hlt : ratio ^ (2 ^ j) < 1 / ((length : ℝ) + 1) := mono.trans_lt hj
  have hratio : ((a : ℝ) ^ (2 ^ j)) / ((b : ℝ) ^ (2 ^ j)) < 1 / ((length : ℝ) + 1) := by
    simpa only [ratio, div_pow] using hlt
  have hbpow : 0 < (b : ℝ) ^ (2 ^ j) := pow_pos hb _
  have hprod : (a : ℝ) ^ (2 ^ j) * ((length : ℝ) + 1) <
      1 * (b : ℝ) ^ (2 ^ j) := (div_lt_div_iff₀ hbpow (by positivity)).mp hratio
  refine ⟨j, ?_⟩
  exact_mod_cast (show (length : ℝ) * (a : ℝ) ^ (2 ^ j) < (b : ℝ) ^ (2 ^ j) by
    nlinarith [pow_nonneg (show 0 ≤ (a : ℝ) by positivity) (2 ^ j)])

private theorem head_eq_of_iterated_square_moments {a b : ℕ} {xs ys : List ℕ}
    (hx : ∀ x ∈ xs, x ≤ a) (hy : ∀ y ∈ ys, y ≤ b)
    (hm : ∀ j : ℕ, moment (2 ^ j) (a :: xs) = moment (2 ^ j) (b :: ys)) : a = b := by
  have no_lt {c d : ℕ} {us vs : List ℕ} (hc : ∀ u ∈ us, u ≤ c)
      (he : ∀ j : ℕ, moment (2 ^ j) (c :: us) = moment (2 ^ j) (d :: vs)) :
      ¬ c < d := by
    intro hcd
    obtain ⟨j, hj⟩ := eventually_dominated hcd (c :: us).length
    have upper := moment_le (2 ^ j) c (c :: us) (by simpa using hc)
    have lower : d ^ (2 ^ j) ≤ moment (2 ^ j) (d :: vs) := by
      rw [moment_cons]
      omega
    exact (not_lt_of_ge ((lower.trans_eq (he j).symm).trans upper)) hj
  exact le_antisymm (not_lt.mp (no_lt hy fun j => (hm j).symm))
    (not_lt.mp (no_lt hx hm))

private theorem sorted_eq_of_iterated_square_moments {xs ys : List ℕ}
    (hxs : xs.Pairwise (fun a b => b ≤ a)) (hys : ys.Pairwise (fun a b => b ≤ a))
    (hxp : 0 ∉ xs) (hyp : 0 ∉ ys)
    (hm : ∀ j : ℕ, moment (2 ^ j) xs = moment (2 ^ j) ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons b ys =>
      have h := hm 0
      have hb : b ≠ 0 := fun e => hyp (by simp [e])
      simp only [pow_zero, moment_one, List.sum_nil, List.sum_cons] at h
      omega
  | cons a xs ih =>
    cases ys with
    | nil =>
      have h := hm 0
      have ha : a ≠ 0 := fun e => hxp (by simp [e])
      simp only [pow_zero, moment_one, List.sum_nil, List.sum_cons] at h
      omega
    | cons b ys =>
      obtain ⟨hxa,hxs⟩ := List.pairwise_cons.mp hxs
      obtain ⟨hyb,hytail⟩ := List.pairwise_cons.mp hys
      obtain rfl := head_eq_of_iterated_square_moments hxa hyb hm
      congr 1
      apply ih (ys := ys) hxs hytail (fun h => hxp (by simp [h])) (fun h => hyp (by simp [h]))
      intro j
      have hj := hm j
      rw [moment_cons, moment_cons] at hj
      exact Nat.add_left_cancel hj

theorem wishpool_solution : wishpool_target_prop := by
  intro n left right hleft hright
  constructor
  · intro products
    exact sorted_eq_of_iterated_square_moments hleft.1 hright.1 hleft.2.1 hright.2.1
      (ballantine_iterated_square_moments (hleft.2.2.trans hright.2.2.symm) products)
  · rintro rfl
    rfl
