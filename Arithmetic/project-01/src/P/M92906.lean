import P.M99734
import P.M02018
import P.M39305
set_option autoImplicit false

noncomputable section

open MvPolynomial NumberField IsDedekindDomain Module w341306 w675311.B w675311.w785506 w675311.C w675311.C.w063826
open IntermediateField hiding map

namespace w675311.L

theorem w940268 : w725441 → w498208 → w409427 → w994244 → w463117 → w026782 := by
  intro o ⟨c₂, p₂, h₂⟩ ⟨c₃, p₃, h₃⟩ ⟨c₄, p₄, h₄⟩ w731930
  have ad := fun f g a b => ((o.w382273 f g).2 a b).1
  have w222759 := fun f g a b => ((o.w382273 f g).2 a b).2.1
  refine ⟨fun σ => c₂ σ + (c₄ (c₃ σ) + (2 * c₃ σ + 1) + c₃ σ * c₃ σ + 1) + 1, ad _ _ (ad _ _ p₂ (ad _ _ (ad _ _ (ad _ _
    (p₄.comp p₃) (ad _ _ (w222759 _ _ (.const 2) p₃) (.const 1))) (w222759 _ _ p₃ p₃)) (.const 1))) (.const 1), ?_⟩
  intro σ N n d K _ _ S hσ
  beta_reduce
  obtain ⟨w450000, w456038, w475049⟩ := w768951 S
  have r2 : 2 ≤ 2 * finrank ℚ K := Nat.le_mul_of_pos_right 2 finrank_pos
  obtain ⟨T, t1, t2⟩ := h₂ σ N n d K S hσ
  refine (v655071 (s := v405209 K) (Real.exp_pos (((2 * finrank ℚ K) ^ c₄ (c₃ σ) * (2 * c₃ σ + 1) + c₃ σ * c₃ σ : ℕ) *
    w063834.v966035 S)).le t2 fun J w494796 => ?_).imp fun U u =>
      ⟨u.1.trans ((mul_le_mul_of_nonneg_right t1 (Real.exp_pos _).le).trans ?_), u.2⟩
  swap
  · rw [← Real.exp_add, ← add_mul]
    refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans w456038))
    exact_mod_cast v132881.ad r2 le_rfl (v132881.ad r2 (v132881.v665522 le_rfl (v132881.v015092 r2 _)) (v132881.v015092 r2 _))
  by_cases ex : ∃ I, v405209 (AlgebraicClosure K) I J
  swap
  · exact ⟨∅, by simpa using (Real.exp_pos _).le, fun I _ b => (ex ⟨I, b⟩).elim⟩
  obtain ⟨-, R, _, _, -, z, -, hz⟩ := ex
  letI := ((algebraMap (AlgebraicClosure K) R).comp (algebraMap K _)).toAlgebra
  have : IsScalarTower K (AlgebraicClosure K) R := .of_algebraMap_eq fun _ => rfl
  have a1 := h₃ σ N n d K S hσ J R z w494796 hz
  have : Finite (R ≃ₐ[AlgebraicClosure K] R) := ENat.card_lt_top.1 (a1.trans_lt (ENat.coe_lt_top _))
  have a2 : Nat.card (R ≃ₐ[AlgebraicClosure K] R) ≤ c₃ σ := by rw [ENat.card_eq_coe_natCard] at a1; exact_mod_cast a1
  have m0 := Nat.mul_pos (Nat.card_pos (α := R ≃ₐ[AlgebraicClosure K] R)) w450000
  obtain ⟨𝓛, l1, w079641⟩ := h₄ (c₃ σ) K (AlgebraicClosure K) _ m0
  have w807418 : ∀ {I : Ideal (v288669 N K)} {x : Fin N → R} {W : IntermediateField K R}, w199692 (I.map (map (algebraMap K (AlgebraicClosure K)))) x →
      W = adjoin K {w | ∃ i j, w = x i / x j} → ∃ y : Fin N → W, w199692 (I.map (map (algebraMap K K))) y :=
    fun h w => v105279 h (o.field N K _ _).1 (fun f m q c => w778720.w443571 q c _) w
  obtain ⟨U, u1, w780697⟩ := v918387 (p := fun (I : Ideal (v288669 N K)) (W : IntermediateField K R) => v407544 n d S I ∧ ∃ x : Fin N → R,
      w199692 (I.map (map (algebraMap K (AlgebraicClosure K)))) x ∧ W = adjoin K {w | ∃ i j, w = x i / x j})
    (w731930 K (AlgebraicClosure K) R _ _ (c₃ σ) 𝓛 w079641 a1
      (fun W ⟨I, _, x, h, w⟩ => ⟨(w807418 h w).elim fun y q => w778720.v704198 q.2, fun a q => by
          obtain ⟨b, r⟩ := w281695 h (q.algHom W.val) (C.w961996.w348245 (w.le a.2))
          exact mem_bot.2 ⟨b, Subtype.ext r⟩, top_unique (h.2.ge.trans (adjoin.mono _ _ _ fun r m => w.ge (subset_adjoin _ _ m)))⟩)
      fun W ⟨I, g, x, h, w⟩ W' ⟨I', g', x', h', w'⟩ O τ α β q i c a b => o.w083538 N n d K _ R S I I' x x' O τ α β g g' h h' (by
          have r := (O.valuation_le_one_iff _).2 (q _ rfl)
          rw [map_inv₀, map_natCast, map_inv₀] at r
          exact le_antisymm ((O.valuation_le_one_iff _).2 (natCast_mem O _)) ((inv_le_one₀ (O.valuation.pos_iff.2 (Nat.cast_ne_zero.2 m0.ne'))).1 r)) i c
        fun i j => ⟨a _ (w.ge (subset_adjoin _ _ ⟨i, j, rfl⟩)), b _ (w'.ge (subset_adjoin _ _ ⟨i, j, rfl⟩))⟩)
  refine ⟨U, v952775 (abs_nonneg _) w456038 w475049 a2 l1 u1, fun I g ⟨R', _, _, x, x', h, h'⟩ => ?_⟩
  obtain ⟨e⟩ := C.w063826.v584265 h' hz
  obtain ⟨I', m, -, y, q, w⟩ := w780697 I _ ⟨g, _, v481252 e h, rfl⟩
  obtain ⟨s, s1⟩ := w807418 (v481252 e h) rfl
  obtain ⟨s', s2⟩ := w807418 q w
  exact ⟨I', m, _, _, _, s, s', s1, s2⟩

end w675311.L
