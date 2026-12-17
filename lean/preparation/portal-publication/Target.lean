import Mathlib

/-- The products from choosing exactly the given number of distinct positions. -/
private def ballantinePositionalProducts : List ℕ → ℕ → List ℕ
  | _, 0 => [1]
  | [], _ + 1 => []
  | a :: parts, k + 1 =>
      (ballantinePositionalProducts parts k).map (fun p => a * p) ++ ballantinePositionalProducts parts (k + 1)

/-- One part per positional choice, with repeated product values retained. -/
def ballantineElementaryImage (k : ℕ) (parts : List ℕ) : Multiset ℕ :=
  (ballantinePositionalProducts parts k : Multiset ℕ)

/-- A partition of weight `n` in weakly decreasing order. -/
def ballantinePartitionOfWeight (n : ℕ) (parts : List ℕ) : Prop :=
  parts.Pairwise (fun a b => b ≤ a) ∧
    0 ∉ parts ∧ parts.sum = n

/-- Ballantine, Beck and Merca, arXiv:2408.13346v1, §4, Conjecture 2. -/
def wishpool_target_prop : Prop :=
  ∀ n : ℕ, ∀ left right : List ℕ,
    ballantinePartitionOfWeight n left →
    ballantinePartitionOfWeight n right →
    (ballantineElementaryImage 2 left = ballantineElementaryImage 2 right ↔ left = right)
