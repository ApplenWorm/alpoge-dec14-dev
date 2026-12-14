module
public import P.M25699

@[expose] public section

namespace w439130.w966260.w930355

theorem w919894 {X X' b b' : ℕ} (hX : 1 ≤ X) (w477127 : X ≤ X') (hb : b ≤ b') :
    X ^ b ≤ X' ^ b' :=
  (Nat.pow_le_pow_right hX hb).trans (Nat.pow_le_pow_left w477127 b')

theorem v721114.mono {X X' b b' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (h : v721114 X b P) (hX : 1 ≤ X)
    (w477127 : X ≤ X') (hb : b ≤ b') : v721114 X' b' P :=
  ⟨h.1.trans hb, h.2.trans (w919894 hX w477127 hb)⟩

theorem w901085.mono {X X' b b' : ℕ} {σ : Type} {q : Polynomial (MvPolynomial σ ℤ)}
    (h : w901085 X b q) (hX : 1 ≤ X) (w477127 : X ≤ X') (hb : b ≤ b') : w901085 X' b' q :=
  ⟨h.1.trans hb, fun k => (h.2 k).mono hX w477127 hb⟩

def v750023.mono {X X' b b' s r d : ℕ} {a : Fin d → ℚ} (S : v750023 X b s r a) (hX : 1 ≤ X) (w477127 : X ≤ X')
    (hb : b ≤ b') : v750023 X' b' s r a where
  left := S.left
  right := S.right
  inv := ⟨S.inv.1, S.inv.2.1, fun i j => (S.inv.2.2.1 i j).trans (w919894 hX w477127 hb),
    fun i j => (S.inv.2.2.2 i j).trans (w919894 hX w477127 hb)⟩
  scale := S.scale
  w087159 := ⟨S.w087159.1, S.w087159.2.trans (w919894 hX w477127 hb)⟩
  eqn := S.eqn
  w211844 := fun i => ⟨(S.w211844 i).1, (S.w211844 i).2.1.mono hX w477127 hb, (S.w211844 i).2.2⟩

theorem w934095 : w413586 :=
  ⟨fun _ _ _ _ _ _ _ _ S hX w477127 hb => ⟨S.mono (by omega) w477127 hb, rfl⟩,
    fun _ _ _ _ _ _ hX w477127 hκ ⟨H, h0, hs, he⟩ => ⟨H, h0, hs.mono (by omega) w477127 hκ, he⟩⟩

end w439130.w966260.w930355
