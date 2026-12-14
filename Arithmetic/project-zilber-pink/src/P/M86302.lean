import P.M67260
import P.M86607
import P.M28889
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w380013.w710869
open Matrix w063846
open w692049 (v080436 Eqv w277309 w962158)
variable {p n m N N' M : ℕ} {a b : w427199 n (w119390 p)} {q : w661628 p} {r : ℝ}
variable {g u x y : U n p}
theorem w111903 (grp : w843167) (red : w450873) (rat : w982080) (w644784 : w460388) : w455117 := fun D C g w996693 => by
  obtain ⟨c1, -, grp⟩ := grp D C g w996693
  obtain ⟨c2, -, red⟩ := red D C g w996693
  obtain ⟨w915672, -, rat⟩ := rat D C g w996693
  refine ⟨c1 + c2 + w915672 + g.s.N * g.s.N + 2, by omega, fun p hp e eg hc P b γ S N bs h => ?_⟩
  have ga := (grp p e eg (by omega)).2.1
  have fr := (red p e eg (by omega)).1
  obtain ⟨-, r1, r2⟩ := rat p e eg (by omega) P b γ bs
  subst eg
  obtain ⟨-, ⟨_, -, -, -, -, _, _, ⟨-, ok, -⟩, -⟩, -⟩ := bs
  choose J w513829 using fun η : S => r2 η (h η η.2).1 (h η η.2).2.1
  have w630743 := fun η η' => (r1 _ _ (w513829 η)).1 _ _ (w513829 η')
  have w367541 := fun η : S => (r1 _ _ (w513829 η)).2 (h η η.2).2.2.1
  have w030712 : ∀ η η', J (η * η') = J η * J η' := fun η η' => ((r1 _ _ (w513829 _)).1 _ _ (w630743 η η').1).2.1 rfl
  let φ : S →* w427199 e.s.N e.K := ⟨⟨J, by
    have := (w790433 e.hH.1 (w367541 1).1).2.1
    rw [← Matrix.mul_one (J 1), ← this, ← Matrix.mul_assoc, ← w030712, one_mul]⟩, w030712⟩
  have o : ∀ η : S, ∃ m, η ^ (m + 1) = 1 := fun η => by
    obtain ⟨u, hu⟩ := (h η η.2).2.2.2.2.1
    have k := fun j => h _ (S.pow_mem η.2 j)
    simp only [← hu, ← Units.val_pow_eq_pow_val] at k
    obtain ⟨m, a, b⟩ := exp hp.out (fun j => (k j).2.2.2) three_pos
    refine ⟨m, Subtype.ext ?_⟩
    rw [SubmonoidClass.coe_pow, ← hu, ← Units.val_pow_eq_pow_val]
    exact (fr P ok).2.2.2 _ ⟨ga (k _).1, a, w061686.2 fun q => coe_units_inv (u ^ (m + 1)) ▸ (w206640.1 b q).w471698 (w968726 q 3) w701782⟩ (k _).2.1
  have i : ∀ η, e.I (φ η) := fun η => w476069.w740360 (e.v224196 (by omega)) (w367541 η).1
  obtain ⟨f, hf⟩ := e.v500975 e.s.N
  refine (Function.Embedding.encard_le (t := Set.univ) ⟨fun η => ⟨f (φ η), trivial⟩, fun η η' k => ?_⟩).trans ?_
  · obtain ⟨m, hm⟩ := o η
    obtain ⟨m', hm'⟩ := o (η ^ m * η')
    have := w844361 w644784 e.toLoc (by omega) (i (η ^ m * η')) (by
      rw [← map_one φ, ← hm, pow_succ, map_mul, map_mul, ← Matrix.mul_sub]
      exact .mul (i _) (hf _ _ (i _) (i _) (w367541 _).2.1 (w367541 _).2.1 (congrArg Subtype.val k).symm)) m'.succ_ne_zero
      (by rw [← map_pow, hm', map_one])
    replace this : η ^ m * η' = 1 := Subtype.ext ((w630743 _ 1).2.2 (this.trans (map_one φ).symm))
    exact (show η = η' by rw [← mul_one η, ← this, ← mul_assoc, ← pow_succ', hm, one_mul])
  · rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, ← Nat.cast_pow, Nat.cast_le]
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod]
    exact Nat.pow_le_pow_right hp.out.pos (by omega)
end w581521.w380013.w710869
