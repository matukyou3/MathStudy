namespace MathStudy
namespace GroupTheory

class MyGroup (G : Type) where
  mul : G → G → G
  one : G
  inv : G → G

  mul_assoc :
    ∀ a b c : G, mul (mul a b) c = mul a (mul b c)

  one_mul :
    ∀ a : G, mul one a = a

  mul_one :
    ∀ a : G, mul a one = a

  inv_mul :
    ∀ a : G, mul (inv a) a = one

  mul_inv :
    ∀ a : G, mul a (inv a) = one

end GroupTheory
end MathStudy
