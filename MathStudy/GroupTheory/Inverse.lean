import MathStudy.GroupTheory.Basic

namespace MathStudy
namespace GroupTheory

variable (G : Type)
variable (mul : G -> G -> G)
variable (one : G)

theorem inverse_unique
  (a b c : G)
  (h_left_one : forall x : G, mul one x = x)
  (h_right_one : forall x : G, mul x one = x)
  (h_assoc : forall x y z : G, mul (mul x y) z = mul x (mul y z))
  (h_ab : mul a b = one)
  (h_ca : mul c a = one) :
  b = c := by
  calc
    b = mul one b := by
      rw [h_left_one b]
    _ = mul (mul c a) b := by
      rw [h_ca]
    _ = mul c (mul a b) := by
      rw [h_assoc c a b]
    _ = mul c one := by
      rw [h_ab]
    _ = c := by
      rw [h_right_one c]

theorem left_cancel
  (a b c : G)
  (inv : G -> G)
  (h_left_one : forall x : G, mul one x = x)
  (h_assoc : forall x y z : G, mul (mul x y) z = mul x (mul y z))
  (h_inv_mul : forall x : G, mul (inv x) x = one)
  (h_left_mul : mul a b = mul a c) :
  b = c := by
  calc
    b = mul one b := by
      rw [h_left_one b]
    _ = mul (mul (inv a) a) b := by
      rw [h_inv_mul a]
    _ = mul (inv a) (mul a b) := by
      rw [h_assoc (inv a) a b]
    _ = mul (inv a) (mul a c) := by
      rw [h_left_mul]
    _ = mul (mul (inv a) a) c := by
      rw [h_assoc (inv a) a c]
    _ = mul one c := by
      rw [h_inv_mul a]
    _ = c := by
      rw [h_left_one c]

theorem right_cancel
  (a b c : G)
  (inv : G -> G)
  (h_right_one : forall x : G, mul x one = x)
  (h_assoc : forall x y z : G, mul (mul x y) z = mul x (mul y z))
  (h_inv_mul : forall x : G, mul x (inv x) = one)
  (h_right_mul : mul a c = mul b c) :
  a = b := by
  calc
    a = mul a one := by
      rw [h_right_one a]
    _ = mul a (mul c (inv c)) := by
      rw [h_inv_mul c]
    _ = mul (mul a c) (inv c) := by
      rw [<- h_assoc a c (inv c)]
    _ = mul (mul b c) (inv c) := by
      rw [h_right_mul]
    _ = mul b (mul c (inv c)) := by
      rw [h_assoc b c (inv c)]
    _ = mul b one := by
      rw [h_inv_mul c]
    _ = b := by
      rw [h_right_one b]



end GroupTheory
end MathStudy
