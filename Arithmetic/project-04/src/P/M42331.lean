module
public import P.M24373

@[expose] public section

namespace w387988.w875162.w287950

private lemma w630556 (Λ : PeriodPair) (z : ℂ) :
    Summable (fun ω : Λ.lattice => ((z - ω) ^ 4)⁻¹) :=
  (Λ.hasSum_sumInvPow z (r := 4) (by norm_num)).summable.congr fun ω => by
    congr 1
    ring

private lemma w417713 {α : Type*} {p : ℕ} {F : Fin p × α → ℂ} {S : Fin p → ℂ}
    (hF : ∀ k, HasSum (fun a => F (k, a)) (S k)) : HasSum F (∑ k, S k) := by
  classical
  have hk : ∀ k, HasSum (fun x : Fin p × α => if x.1 = k then F x else 0) (S k) := by
    intro k
    have hinj : Function.Injective (fun a : α => (k, a)) := fun a b h => (Prod.mk.inj h).2
    rw [← hinj.hasSum_iff]
    · simpa [Function.comp_def] using hF k
    · intro x hx
      refine ite_eq_right_iff.2 fun h => ?_
      exact absurd ⟨x.2, by rw [← h]⟩ hx
  simpa using hasSum_sum (s := Finset.univ) fun k _ => hk k

private def w484596 (Λ Λ' : PeriodPair) (p : ℕ) (t : ℂ)
    (h₁ : ∀ w, w ∈ Λ'.lattice ↔ ∃ k < p, w - k * t ∈ Λ.lattice) :
    Fin p × Λ.lattice → Λ'.lattice :=
  fun x => ⟨((x.1 : ℕ) : ℂ) * t + x.2,
    (h₁ _).2 ⟨x.1, x.1.2, by rw [add_sub_cancel_left]; exact x.2.2⟩⟩

private lemma w132404 (Λ Λ' : PeriodPair) (p : ℕ) (t : ℂ)
    (h₁ : ∀ w, w ∈ Λ'.lattice ↔ ∃ k < p, w - k * t ∈ Λ.lattice)
    (h₂ : ∀ k < p, ∀ k' < p, ((k : ℂ) - k') * t ∈ Λ.lattice → k = k') :
    Function.Bijective (w484596 Λ Λ' p t h₁) := by
  constructor
  · rintro ⟨k, ω⟩ ⟨k', ω'⟩ h
    have h' : ((k : ℕ) : ℂ) * t + ω = ((k' : ℕ) : ℂ) * t + ω' := congrArg Subtype.val h
    have hmem : (((k : ℕ) : ℂ) - ((k' : ℕ) : ℂ)) * t ∈ Λ.lattice := by
      have : (((k : ℕ) : ℂ) - ((k' : ℕ) : ℂ)) * t = (ω' : ℂ) - ω := by linear_combination h'
      rw [this]
      exact Λ.lattice.sub_mem ω'.2 ω.2
    have w058584 : k = k' := Fin.ext (h₂ k k.2 k' k'.2 hmem)
    subst w058584
    have hω : ω = ω' := Subtype.ext (by linear_combination h')
    rw [hω]
  · intro w
    obtain ⟨k, hk, hw⟩ := (h₁ w).1 w.2
    refine ⟨(⟨k, hk⟩, ⟨(w : ℂ) - k * t, hw⟩), Subtype.ext ?_⟩
    simp [w484596]

theorem w850844 : w622249 := by
  intro Λ Λ' p t z h₁ h₂
  let e := Equiv.ofBijective _ (w132404 Λ Λ' p t h₁ h₂)
  rw [← e.tsum_eq (fun w : Λ'.lattice => ((z - (w : ℂ)) ^ 4)⁻¹),
    ← Fin.sum_univ_eq_sum_range (fun k : ℕ => ∑' ω : Λ.lattice, ((z - k * t - ω) ^ 4)⁻¹) p]
  refine (w417713 fun k => ?_).tsum_eq
  have w990265 : (fun ω : Λ.lattice => ((z - (e (k, ω) : ℂ)) ^ 4)⁻¹) =
      fun ω : Λ.lattice => ((z - ((k : ℕ) : ℂ) * t - ω) ^ 4)⁻¹ := by
    funext ω
    simp only [e, Equiv.ofBijective_apply, w484596, sub_sub]
  rw [w990265]
  exact (w630556 Λ _).hasSum

end w387988.w875162.w287950
