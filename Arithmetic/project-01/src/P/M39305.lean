import P.M17918
import P.M26928
import P.M89121
import P.M41436
set_option autoImplicit false

namespace w675311.C
open MvPolynomial NumberField IsDedekindDomain Module w341306 w675311.B w675311.w785506 w063826
open IntermediateField hiding map

theorem w063826.v584265 {Ω R R' : Type} [Field Ω] [Field R] [Field R'] [Algebra Ω R] [Algebra Ω R'] {N : ℕ} {P : Ideal (v288669 N Ω)} {x : Fin N → R} {x' : Fin N → R'}
    (h : w199692 P x) (h' : w199692 P x') : Nonempty (R ≃ₐ[Ω] R') := by
  have e : ∀ f m, IsHomogeneous f m → (aeval x f = 0 ↔ aeval x' f = 0) := fun f m q => (h.1 f m q).symm.trans (h'.1 f m q)
  have z : ∀ l, x l = 0 ↔ x' l = 0 := fun l => by simpa using e (X l) 1 (isHomogeneous_X _ _)
  by_cases n : ∃ l, x l ≠ 0
  · obtain ⟨l, n⟩ := n
    have n' := mt (z l).2 n
    refine w778720.v939934 (w778720.w225675 n h.2) (w778720.w225675 n' h'.2) fun f => ?_
    obtain ⟨g, p, q⟩ := w778720.w575453 l f
    exact (q R x n).symm.trans ((e g _ p).trans (q R' x' n'))
  · have k : ∀ l, x l = 0 := fun l => by_contra fun r => n ⟨l, r⟩
    refine w778720.v939934 (y := (0 : Fin N → R)) (y₂ := (0 : Fin N → R')) (top_unique (h.2.ge.trans (adjoin.mono _ _ _ fun w ⟨i, j, a⟩ => ⟨i, by simp [a, k]⟩)))
      (top_unique (h'.2.ge.trans (adjoin.mono _ _ _ fun w ⟨i, j, a⟩ => ⟨i, by simp [a, (z i).1 (k i)]⟩))) fun f => by simp

theorem w118029 : w725441 → w290130 → w339860 → w060526 → w573717 → w463117 → w965656.w374723 := by
  intro o ⟨c₁, p₁, h₁⟩ ⟨c₂, p₂, h₂⟩ ⟨c₃, p₃, h₃⟩ ⟨c₄, p₄, h₄⟩ w731930
  have ad := fun f g a b => ((o.w382273 f g).2 a b).1
  have w222759 := fun f g a b => ((o.w382273 f g).2 a b).2.1
  refine ⟨fun σ => c₁ σ + (c₂ σ + (c₄ (σ + c₃ σ) * (2 * c₃ σ + 1) + c₃ σ * c₃ σ)), ad _ _ p₁ (ad _ _ p₂ (ad _ _ (w222759 _ _ (p₄.comp (ad _ _ .id p₃))
    (ad _ _ (w222759 _ _ (.const 2) p₃) (.const 1))) (w222759 _ _ p₃ p₃))), ?_⟩
  rintro N n d K _ _ S _ rfl
  obtain ⟨w450000, w456038, w475049⟩ := w768951 S
  generalize hσ : N + d + finrank ℚ K = σ
  refine ⟨fun I g => ?_, ?_⟩
  · obtain ⟨L, R, _, _, _, _, _, x, t, χ, a1, a2, a3, w560602, w531508, w142267, a7⟩ := h₁ σ N n d K S hσ.le I g
    exact ⟨L, R, _, ‹_›, _, _, _, x, t, χ, a1.trans le_self_add, a2, a3, w560602, w531508, w142267.trans le_self_add,
      fun α => (a7 α).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 le_self_add) (zero_le_one.trans w456038))⟩
  obtain ⟨T, t1, t2⟩ := h₂ σ N n d K S hσ.le
  refine (v655071 (s := v405209 K) (Real.exp_pos ((c₄ (σ + c₃ σ) * (2 * c₃ σ + 1) + c₃ σ * c₃ σ : ℕ) * w063834.v966035 S)).le t2 fun J w494796 => ?_).imp fun U u =>
    ⟨u.1.trans ((mul_le_mul_of_nonneg_right t1 (Real.exp_pos _).le).trans ?_), u.2⟩
  swap
  · rw [← Real.exp_add, ← add_mul, ← Nat.cast_add]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (Nat.cast_le.2 le_add_self) (zero_le_one.trans w456038))
  by_cases ex : ∃ I, v405209 (AlgebraicClosure K) I J
  swap
  · exact ⟨∅, by simpa using (Real.exp_pos _).le, fun I _ b => (ex ⟨I, b⟩).elim⟩
  obtain ⟨-, R, _, _, -, z, -, hz⟩ := ex
  letI := ((algebraMap (AlgebraicClosure K) R).comp (algebraMap K _)).toAlgebra
  have : IsScalarTower K (AlgebraicClosure K) R := .of_algebraMap_eq fun _ => rfl
  have a1 := h₃ σ N n d K S hσ.le J R z w494796 hz
  have : Finite (R ≃ₐ[AlgebraicClosure K] R) := ENat.card_lt_top.1 (a1.trans_lt (ENat.coe_lt_top _))
  have a2 : Nat.card (R ≃ₐ[AlgebraicClosure K] R) ≤ c₃ σ := by rw [ENat.card_eq_coe_natCard] at a1; exact_mod_cast a1
  have m0 := Nat.mul_pos (Nat.card_pos (α := R ≃ₐ[AlgebraicClosure K] R)) w450000
  obtain ⟨𝓛, l1, w079641⟩ := h₄ (σ + c₃ σ) K (AlgebraicClosure K) _ (by omega) m0
  have w807418 : ∀ {I : Ideal (v288669 N K)} {x : Fin N → R} {W : IntermediateField K R}, w199692 (I.map (map (algebraMap K (AlgebraicClosure K)))) x →
      W = adjoin K {w | ∃ i j, w = x i / x j} → ∃ y : Fin N → W, w199692 (I.map (map (algebraMap K K))) y :=
    fun h w => v105279 h (o.field N K _ _).1 (fun f m q c => w778720.w443571 q c _) w
  obtain ⟨U, u1, w780697⟩ := v918387 (p := fun (I : Ideal (v288669 N K)) (W : IntermediateField K R) => v407544 n d S I ∧ ∃ x : Fin N → R,
      w199692 (I.map (map (algebraMap K (AlgebraicClosure K)))) x ∧ W = adjoin K {w | ∃ i j, w = x i / x j})
    (w731930 K (AlgebraicClosure K) R _ _ (c₃ σ) 𝓛 (fun L r => w079641 L (r.trans (Nat.cast_le.2 le_add_self))) a1
      (fun W ⟨I, _, x, h, w⟩ => ⟨(w807418 h w).elim fun y q => w778720.v704198 q.2, fun a q => by
          obtain ⟨b, r⟩ := w281695 h (q.algHom W.val) (w961996.w348245 (w.le a.2))
          exact mem_bot.2 ⟨b, Subtype.ext r⟩, top_unique (h.2.ge.trans (adjoin.mono _ _ _ fun r m => w.ge (subset_adjoin _ _ m)))⟩)
      fun W ⟨I, g, x, h, w⟩ W' ⟨I', g', x', h', w'⟩ O τ α β q i c a b => o.w083538 N n d K _ R S I I' x x' O τ α β g g' h h' (by
          have r := (O.valuation_le_one_iff _).2 (q _ rfl)
          rw [map_inv₀, map_natCast, map_inv₀] at r
          exact le_antisymm ((O.valuation_le_one_iff _).2 (natCast_mem O _)) ((inv_le_one₀ (O.valuation.pos_iff.2 (Nat.cast_ne_zero.2 m0.ne'))).1 r)) i c
        fun i j => ⟨a _ (w.ge (subset_adjoin _ _ ⟨i, j, rfl⟩)), b _ (w'.ge (subset_adjoin _ _ ⟨i, j, rfl⟩))⟩)
  refine ⟨U, v952775 (abs_nonneg _) w456038 w475049 a2 l1 u1, fun I g ⟨R', _, _, x, x', h, h'⟩ => ?_⟩
  obtain ⟨e⟩ := w063826.v584265 h' hz
  obtain ⟨I', m, -, y, q, w⟩ := w780697 I _ ⟨g, _, v481252 e h, rfl⟩
  obtain ⟨s, s1⟩ := w807418 (v481252 e h) rfl
  obtain ⟨s', s2⟩ := w807418 q w
  exact ⟨I', m, _, _, _, s, s', s1, s2⟩

end w675311.C
