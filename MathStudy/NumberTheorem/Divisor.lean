namespace MathStudy.NumberTheory

def Divides (a b : Nat) : Prop :=
  ∃ k : Nat, b = a * k


theorem divides_add
  (a b c :Nat)
  (hb : Divides a b)
  (hc : Divides a c):
  Divides a (b + c) := by

  cases hb with
  | intro x hx =>
  cases hc with
  | intro y hy =>
  exists  x + y
  rw [hx, hy]
  rw [Nat.left_distrib]


example
  (x :Nat):
  Divides x x :=by
  unfold Divides
  exists 1
  rw[Nat.mul_one]
