import P.M93984
import P.M79693

set_option autoImplicit false
noncomputable section
open MvPolynomial Topology w341306 MeasureTheory
open Filter hiding map
namespace w675311.B

theorem w384822 : w639336 → w766228 := by
  intro o k E L J _ _ _ _ _ _ _ _ _ n r m p κ τ δ y A₀ η D ω hb hr hg N d N' d' q e' q' l S G x x₂ G' P P₂ z _ hp hp₂
  have w684590 := o.w018069
  have w035823 := o.w060711
  clear hp₂
  have : CharZero k := (algebraMap k ℂ).charZero
  obtain ⟨T, w292459, hT⟩ := o.w780749 _ _ _ _ _ E _ G' hp.w002935
  refine ⟨T, w292459, fun A τ₁ y₁ G₁ w315772 P₁ P₃ fg w878625 hτ hy _ hG' hP _ => ?_⟩
  have inj : Function.Injective (A.val : A →+* E) := Subtype.val_injective
  have w942729 := (hT A _ w315772 inj (fun t ht => ⟨⟨t, w878625 ht⟩, rfl⟩) hG').2.1
  subst hP hG'
  let j : A →ₐ[k] L := (IsScalarTower.toAlgHom k E L).comp A.val
  have w626790 (f : v288669 N' A) : eval₂ (algebraMap E L) z (map (A.val : A →+* E) f) = eval₂ (j : A →+* L) z f := eval₂_map _ _ _ _
  have w617383 : A₀ ≤ A := hr.gen ▸ Algebra.adjoin_le (Set.range_subset_iff.2 fun i => hy i ▸ (y₁ i).2)
  have w170424 : IsTranscendenceBasis k (Sum.elim (fun i => algebraMap E L (τ i)) η) := by
    convert (isTranscendenceBasis_equiv (Equiv.sumComm _ _)).2 (hb.basis.sumElim_comp hg.basis) using 1
    ext (i | i) <;> rfl
  have one' (β : Fin q) (t : Fin (m + 1)) : ∃ c : NNReal, ∀ (U : Set (Fin p → ℂ)) (Φ : (Fin p → ℂ) → A →ₐ[k] ℂ) (V : ℕ → Set ((Fin p → ℂ) × (Fin r × Fin n → ℂ)))
      (w : ℕ → (Fin p → ℂ) × (Fin r × Fin n → ℂ) → Fin N' → ℂ), w166675 τ₁ U Φ →
      (∀ i, MeasurableSet (V i) ∧ ∀ s ∈ V i, s.1 ∈ U ∧ AnalyticAt ℂ (w i) s ∧ eval₂ (Φ s.1 : A →+* ℂ) (w i s) (P₁.h β) ≠ 0 ∧
        (∀ᶠ s' in 𝓝 s, w662836 (gen w315772) (Φ s'.1 : A →+* ℂ) (w i s')) ∧ ∀ i', ∀ s' ∈ V i', ∀ u : ℂ, s'.1 = s.1 → w i' s' = u • w i s → i' = i ∧ s' = s) →
      ∑' i, ∫⁻ s in V i, ‖P₁.v489398 (Φ s.1 : A →+* ℂ) β (w i s) (fun a => fderiv ℂ (w i) s (0, Pi.single a 1)) * Φ s.1 (v122109 y₁ t ^ κ)‖ₑ ^ 2 ≤ c := by
    by_cases hz : P₁.h β = 0
    · refine ⟨0, fun U Φ V w _ hV => ?_⟩
      have : ∀ i, V i = ∅ := fun i => Set.eq_empty_of_forall_notMem fun s hs => ((hV i).2 s hs).2.2.1 (by rw [hz, eval₂_zero])
      simp [this]
    obtain ⟨h1, h2, h3⟩ := hp.hom β
    obtain ⟨v1, -, v3⟩ := hp.val β fun u => hz (map_injective _ inj (u.trans (map_zero _).symm))
    have e0 : 0 < e' := hp.pos
    let ψ : Fin r × Fin n → v288669 N' A := fun v => P₁.ψ β v.1 (S β v.1 v.2)
    have hh : (P₁.h β).IsHomogeneous e' := .of_map inj h1
    have hgm : ∀ s, (w618352.w656176 e' (P₁.u β) ψ s).IsHomogeneous e' := by
      rintro (s | _ | s)
      · have := (isHomogeneous_X A s.1).mul (isHomogeneous_X_pow (R := A) s.2 (e' - 1))
        rwa [Nat.add_sub_cancel' e0] at this
      · exact .of_map inj h2
      · exact .of_map inj ((h3 s.1).2 _)
    have h0 : eval₂ (j : A →+* L) z (P₁.h β) ≠ 0 := w626790 _ ▸ v1
    let ρ₀ : MvPolynomial _ A →ₐ[k] L := aevalTower j fun s => eval₂ (j : A →+* L) z (w618352.w656176 e' (P₁.u β) ψ s) / eval₂ (j : A →+* L) z (P₁.h β)
    have w373212 (c : A) : ρ₀ (C c) = j c := aevalTower_C _ _ _
    have w162929 (s) : ρ₀ (X s) = eval₂ (j : A →+* L) z (w618352.w656176 e' (P₁.u β) ψ s) / eval₂ (j : A →+* L) z (P₁.h β) := aevalTower_X _ _ _
    have sj := ρ₀.rangeRestrict_surjective
    have fr : IsFractionRing ρ₀.range L := by
      refine w618352.w348245 _ (fun u => ?_) _ ?_ hp.top
      · have := hr.w348245
        obtain ⟨a', b', -, rfl⟩ := IsFractionRing.div_surjective A₀ u
        exact ⟨_, ⟨_, w373212 ⟨a', w617383 a'.2⟩⟩, _, ⟨_, w373212 ⟨b', w617383 b'.2⟩⟩, map_div₀ _ _ _⟩
      · rintro _ ⟨i, i', rfl⟩
        refine ⟨_, ⟨_, w162929 (.inl (i, i'))⟩, _, ⟨_, w162929 (.inl (i', i'))⟩, ?_⟩
        simp only [w618352.w656176, Sum.elim_inl, eval₂_mul, eval₂_pow, eval₂_X]
        by_cases z0 : z i' = 0
        · simp [z0]
        · field_simp
    have w368456 : ρ₀.range.FG := by
      have f1 : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType _).1 fg
      have f2 : Algebra.FiniteType k (MvPolynomial (Fin N' × Fin N' ⊕ Option (Fin r × Fin n)) A) := f1.trans inferInstance
      exact (Subalgebra.fg_iff_finiteType _).2 (.of_surjective _ sj)
    let ζ : Fin p ⊕ Fin r × Fin n → ρ₀.range := fun s => ρ₀.rangeRestrict (Sum.elim (fun i => C (τ₁ i)) (fun v => X (.inr (some v))) s)
    have w617143 (i) : (ζ (.inl i) : L) = algebraMap E L (τ i) := (w373212 _).trans (congrArg _ (hτ i))
    have w020316 (v) : (ζ (.inr v) : L) = (P₁.w910061 (A.val : A →+* E)).v749107 (algebraMap E L) β z v.1 (S β v.1 v.2) := (w162929 _).trans (congrArg₂ _ (w626790 _).symm (w626790 _).symm)
    have dt : ρ₀ (X (.inr none)) * (Matrix.of fun s s' => D s (ζ s')).det = ω := by
      rw [w618352.w683382 _ fun s i => (congrArg (D s) (w617143 i)).trans (hg.dual s (.inl i)), ← v3]
      exact congrArg₂ _ ((w162929 _).trans (congrArg₂ _ (w626790 _).symm (w626790 _).symm)) (congrArg _ (Matrix.ext fun s s' => congrArg (D _) (w020316 s')))
    have d0 := right_ne_zero_of_mul (dt ▸ hg.ne)
    obtain ⟨D', d1, d2⟩ := w618352.v761929 D (fun s => ζ s) d0
    have w639108 : j (v122109 y₁ t) = algebraMap E L (v122109 y t) := by
      refine Fin.cases ((map_one j).trans (map_one _).symm) (fun i => ?_) t
      exact congrArg (algebraMap E L) (hy i)
    obtain ⟨c, hc⟩ := w035823 k L _ ρ₀.range ζ D' (ρ₀.rangeRestrict (X (.inr none) * C (v122109 y₁ t ^ κ))) w368456 (w618352.v469795 (o.w643805 k L).1 D _ _ w170424 hg.dual d0) d1 fun O hO => by
      obtain ⟨u, u1, w780697⟩ := hg.reg t O hO
      refine ⟨u, u1, ?_⟩
      rw [← d2, ← dt, mul_right_comm, map_mul, map_mul O.valuation (Matrix.det _)] at w780697
      refine le_of_eq_of_le (congrArg _ ?_) (le_of_mul_le_mul_right w780697 (zero_lt_iff.2 ((map_ne_zero _).2 d0)))
      change ρ₀ _ = _
      rw [map_mul, w373212, map_pow, w639108]
    refine ⟨c, w618352.v537254 (e := e') (P₁.h β) (P₁.u β) ψ τ₁ _ (w662836 (gen w315772)) (fun _ _ g => g.1) _ sj (fun φ w g w579066 Q w828684 => ?_) c hc⟩
    obtain ⟨s, f, f1, f2⟩ := w618352.w475112 hh hgm Q
    have w207706 : eval₂ (j : A →+* L) z f = 0 := (f2 L _ z h0).symm.trans (mul_eq_zero_of_left (congrArg Subtype.val w828684) _)
    have w816711 := w684590 _ _ A E _ _ w315772 f inj w942729 ((hp.w630204.2 _ _ (f1.map _)).2 ((w626790 f).trans w207706)) ℂ φ w g
    exact (mul_eq_zero.1 ((f2 ℂ φ w w579066).trans w816711)).resolve_right (pow_ne_zero _ w579066)
  choose c hc using one'
  obtain ⟨B, hB⟩ := w618352.v569708 (X := (Fin p → ℂ) × (Fin r × Fin n → ℂ)) κ c
  refine ⟨B, fun U Φ V w β hU hV => le_of_eq_of_le ?_ (hB V β (fun b i s => P₁.v489398 (Φ s.1 : A →+* ℂ) b (w i s) fun a => fderiv ℂ (w i) s (0, Pi.single a 1))
    (fun t s => Φ s.1 (v122109 y₁ t)) (fun i t => ?_) fun b t => ?_)⟩
  · simp only [v122109, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, map_one, norm_one, one_pow]
  · refine (ContinuousOn.aemeasurable (fun s hs => ContinuousAt.continuousWithinAt ?_) (hV i).1).enorm.pow_const 2
    obtain ⟨a1, a2, a3, -⟩ := (hV i).2 s hs
    have w079063 (c : A) : AnalyticAt ℂ (fun u : (Fin p → ℂ) × (Fin r × Fin n → ℂ) => (Φ u.1 : A →+* ℂ) c) s :=
      AnalyticAt.comp (g := fun u => Φ u c) (hU.2.1 c _ a1) analyticAt_fst
    exact (w618352.w506347 w079063 a2 _ _ _ a3 _).mul ((w079063 _).continuousAt.pow κ)
  · simp only [← map_pow]
    refine hc b t U Φ (fun i => {s ∈ V i | β i = b}) w hU fun i => ⟨(hV i).1.inter (.const _), fun s hs => ?_⟩
    obtain ⟨a1, a2, a3, w560602, w531508⟩ := (hV i).2 s hs.1
    exact ⟨a1, a2, hs.2 ▸ a3, w560602, fun i' s' h' => w531508 i' s' h'.1⟩

end w675311.B
