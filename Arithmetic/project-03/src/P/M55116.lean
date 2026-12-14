module
public import P.M38405

@[expose] public section

noncomputable section
namespace w439130.w611278.Dual

namespace w125239

theorem w635246 {E H : Type} [Field E] [Algebra w687479 E] [AddCommGroup H] (Θ : w510663 E H)
    {a a' : H} (h : ∀ x, Θ.t a x = Θ.t a' x) : a = a' := by
  have h0 : a - a' = 0 := Θ.faithful _ fun y => by
    obtain ⟨z, rfl⟩ := (Θ.t a').surjective y
    rw [← Θ.w476676, sub_add_cancel, h]
  exact sub_eq_zero.1 h0

end w125239

open w125239 in
public theorem w853879 : w088187 := by
  intro w551916 E H _ _ _ _ Θ Φ _ _ i₁ i₂ μ G G' w451795 w576170
  classical
  obtain ⟨w728137, w952903⟩ := w451795
  have hex : ∀ a b : H, ∃ τ : Φ ≃ₐ[w687479] Φ, ((∀ x, τ (i₁ x) = i₁ (Θ.t a x)) ∧ ∀ x, τ (i₂ x) = i₂ (Θ.t b x)) ∧
      ∀ τ' : Φ ≃ₐ[w687479] Φ, ((∀ x, τ' (i₁ x) = i₁ (Θ.t a x)) ∧ ∀ x, τ' (i₂ x) = i₂ (Θ.t b x)) → τ' = τ :=
    fun a b => w551916 E E Φ i₁ i₂ w728137 (Θ.t a) (Θ.t b)
  choose τ hτ huniq using hex
  have hcomp : ∀ a b a' b' y, τ a' b' (τ a b y) = τ (a' + a) (b' + b) y := by
    intro a b a' b' y
    have w047994 : ∀ x, ((τ a b).trans (τ a' b')) (i₁ x) = i₁ (Θ.t (a' + a) x) := fun x => by
      rw [AlgEquiv.trans_apply, (hτ a b).1, (hτ a' b').1, Θ.w476676]
    have w260135 : ∀ x, ((τ a b).trans (τ a' b')) (i₂ x) = i₂ (Θ.t (b' + b) x) := fun x => by
      rw [AlgEquiv.trans_apply, (hτ a b).2, (hτ a' b').2, Θ.w476676]
    rw [← huniq (a' + a) (b' + b) _ ⟨w047994, w260135⟩, AlgEquiv.trans_apply]
  set e : H → Φ := fun m => μ (Θ.r m) / i₂ (Θ.r m) with he
  have hi₂ : ∀ m, i₂ (Θ.r m) ≠ 0 := fun m => (map_ne_zero i₂).2 (Θ.w316633 m)
  have he0 : ∀ m, e m ≠ 0 := fun m => div_ne_zero ((map_ne_zero μ).2 (Θ.w316633 m)) (hi₂ m)
  have w812574 : ∀ a ∈ G, ∀ b' ∈ G', ∀ b, τ a b (e b') * e b = e (b' + b) := by
    intro a ha b' hb' b
    have h1 : τ a b (μ (Θ.r b')) = μ (Θ.t b (Θ.r b')) := by
      rw [w952903 (τ a b) a b (hτ a b).1 (hτ a b).2, show a + b = b + a from add_comm a b, Θ.w476676,
        (w576170.2 b').1 hb' a ha]
    have h2 : τ a b (i₂ (Θ.r b')) = i₂ (Θ.t b (Θ.r b')) := (hτ a b).2 _
    obtain ⟨c, hc⟩ := Θ.w771766 b' b
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [zero_smul] at hc
      exact Θ.w316633 _ hc
    have hX : Θ.t b (Θ.r b') ≠ 0 := (map_ne_zero (Θ.t b)).2 (Θ.w316633 b')
    have hX2 : i₂ (Θ.t b (Θ.r b')) ≠ 0 := (map_ne_zero i₂).2 hX
    have hC : algebraMap w687479 Φ c ≠ 0 := (map_ne_zero _).2 hc0
    simp only [he]
    rw [map_div₀, h1, h2, hc, map_smul, map_smul, map_mul, map_mul, Algebra.smul_def, Algebra.smul_def]
    have := hi₂ b
    field_simp
  let f : ↥G × ↥G' → (Φ →* Φ) := fun h =>
    { toFun := τ h.1 h.2, map_one' := map_one _, map_mul' := map_mul _ }
  have hf : Function.Injective f := by
    rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩ hab
    have hx : ∀ y, τ a b y = τ a' b' y := fun y => DFunLike.congr_fun hab y
    have h1 : a = a' := w635246 Θ fun x => by
      have h := hx (i₁ x)
      rw [(hτ a b).1, (hτ a' b').1] at h
      exact (i₁ : E →+* Φ).injective h
    have h2 : b = b' := w635246 Θ fun x => by
      have h := hx (i₂ x)
      rw [(hτ a b).2, (hτ a' b').2] at h
      exact (i₂ : E →+* Φ).injective h
    subst h1 h2
    rfl
  haveI : Fintype (↥G × ↥G') := Fintype.ofFinite _
  have hli : LinearIndependent Φ (fun h => (f h : Φ → Φ)) := (linearIndependent_monoidHom Φ Φ).comp f hf
  obtain ⟨θ, hθ⟩ : ∃ θ : Φ, ∑ h : ↥G × ↥G', e h.2 * τ h.1 h.2 θ ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have hsum : ∑ h : ↥G × ↥G', (fun h : ↥G × ↥G' => e h.2) h • (f h : Φ → Φ) = 0 := by
      funext y
      simpa [f, Finset.sum_apply] using hcon y
    exact he0 _ (Fintype.linearIndependent_iff.1 hli _ hsum (0, 0))
  refine ⟨_, hθ, ?_⟩
  intro τ' a ha b hb h1 h2
  rw [huniq a b τ' ⟨h1, h2⟩]
  have w036682 : τ a b (∑ h : ↥G × ↥G', e h.2 * τ h.1 h.2 θ) * e b = ∑ h : ↥G × ↥G', e h.2 * τ h.1 h.2 θ := by
    rw [map_sum, Finset.sum_mul]
    let g : ↥G × ↥G' := (⟨a, ha⟩, ⟨b, hb⟩)
    calc ∑ h : ↥G × ↥G', τ a b (e h.2 * τ h.1 h.2 θ) * e b
        = ∑ h : ↥G × ↥G', (fun k : ↥G × ↥G' => e k.2 * τ k.1 k.2 θ) (Equiv.addLeft g h) := by
          refine Finset.sum_congr rfl fun h _ => ?_
          simp only [Equiv.coe_addLeft, Prod.fst_add, Prod.snd_add, AddSubgroup.coe_add, g]
          rw [map_mul, hcomp, mul_right_comm, w812574 a ha h.2 h.2.2 b, add_comm (h.2 : H) b]
      _ = ∑ h : ↥G × ↥G', e h.2 * τ h.1 h.2 θ :=
          Equiv.sum_comp (Equiv.addLeft g) (fun k : ↥G × ↥G' => e k.2 * τ k.1 k.2 θ)
  calc τ a b (∑ h : ↥G × ↥G', e h.2 * τ h.1 h.2 θ) * μ (Θ.r b)
      = τ a b (∑ h : ↥G × ↥G', e h.2 * τ h.1 h.2 θ) * e b * i₂ (Θ.r b) := by
        rw [mul_assoc, he, div_mul_cancel₀ _ (hi₂ b)]
    _ = (∑ h : ↥G × ↥G', e h.2 * τ h.1 h.2 θ) * i₂ (Θ.r b) := by rw [w036682]

end w439130.w611278.Dual
