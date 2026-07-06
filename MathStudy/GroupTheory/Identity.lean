import MathStudy.GroupTheory.Basic

namespace MathStudy
namespace GroupTheory

variable (G : Type)
variable (mul : G → G → G)

theorem identity_unique
  (e e' : G)
  (h_left_e : ∀ x : G, mul e x = x)
  (h_right_e' : ∀ x : G, mul x e' = x) :
  e = e' := by
  rw [← h_right_e' e]
  rw [h_left_e e']

end GroupTheory
end MathStudy
