module

public import P.M17797

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace w357961.w080701
variable {Γ Δ Θ : Type}

theorem w824000 (I : Finset v642603) : w369767 (w886509 I) := by
  refine ⟨w063112.w977788 I, fun c => ?_⟩
  rw [← w063112.w629870 I c, map_measureReal_apply (w063112.w357407 I) MeasurableSet.of_discrete]
  rfl

theorem w369767.w205776 [Fintype Γ] {E : w131897 → Γ} (h : w369767 E) (g : w328301) : w369767 (w205776 g E) :=
  ⟨h.1.w205776 g, fun c => (w428642 g (h.1.comp (· = c))).trans (h.2 c)⟩

theorem w369767.comp [Fintype Γ] [Fintype Δ] {E : w131897 → Γ} (h : w369767 E) {f : Γ → Δ} (hf : v527728 f) :
    w369767 (f ∘ E) := by
  classical
  refine ⟨h.1.comp f, fun c => (w063112.w134808 h (f · = c)).trans ?_⟩
  have hΓ : (Fintype.card Γ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨E 0⟩).ne'
  have hΔ : (Fintype.card Δ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨c⟩).ne'
  rw [w932335.v780494, div_eq_div_iff hΓ hΔ, one_mul, ← hf c, Nat.cast_mul, Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem w546029 [Fintype Γ] [Fintype Δ] (e : Γ ≃ Δ) : v527728 e := fun c => by
  have : Unique {a // e a = c} :=
    ⟨⟨⟨e.symm c, e.apply_symm_apply c⟩⟩, fun a => Subtype.ext (e.eq_symm_apply.2 a.2)⟩
  rw [Nat.card_unique, one_mul, Fintype.card_congr e]

theorem w904530 [Fintype Γ] [Fintype Δ] [AddCommGroup Γ] [AddCommGroup Δ] (f : Γ →+ Δ)
    (hf : Function.Surjective f) : v527728 f := fun c => by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.card_univ (α := Γ),
    Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ) (t := Finset.univ) fun _ _ => Finset.mem_univ _,
    Finset.sum_congr rfl fun c' _ => AddMonoidHom.card_fiber_eq_of_mem_range f (hf c') (hf c),
    Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

namespace w063112
theorem w523873 [Fintype Γ] [Fintype Δ] {E : w131897 → Γ} (h : w369767 E) (e : Γ ≃ Δ) : w369767 fun ω => e (E ω) :=
  h.comp (w546029 e)

theorem w880111 {Z : w131897 → Γ} {Z' : w131897 → Δ} (h : Indep Z Z') (P : Γ → Prop) (Q : Δ → Prop) :
    v780494 (fun ω => P (Z ω) ∧ Q (Z' ω)) = v780494 (fun ω => P (Z ω)) * v780494 fun ω => Q (Z' ω) := by
  classical
  obtain ⟨s, hs⟩ := w620169 h.1
  obtain ⟨t, ht⟩ := w620169 h.2.1
  rw [w744597 (h.1.v908891 h.2.1) (fun x => P x.1 ∧ Q x.2) (s := s ×ˢ t) fun ω => Finset.mem_product.2 ⟨hs ω, ht ω⟩,
    w744597 h.1 P hs, w744597 h.2.1 Q ht, Finset.sum_mul_sum, ← Finset.sum_product', ← Finset.filter_product]
  refine Finset.sum_congr (by congr) fun x _ => ?_
  rw [← h.2.2]
  exact w262259 fun ω => Prod.ext_iff

theorem w656511 (Z : w131897 → Γ) : w704569 Z Z := fun _ _ e => e
theorem w918754 (Z : w131897 → Γ) (Z' : w131897 → Δ) : w704569 Z (v908891 Z Z') := fun _ _ e => congrArg Prod.fst e
theorem w240671 (Z : w131897 → Γ) (Z' : w131897 → Δ) : w704569 Z' (v908891 Z Z') := fun _ _ e => congrArg Prod.snd e

theorem w812984 [Fintype Γ] [Fintype Δ] {E : w131897 → Γ} {E' : w131897 → Δ} (h : w369767 (v908891 E E')) : w369767 E := by
  refine ⟨h.1.w966344 (w918754 E E'), fun c => ?_⟩
  have hΔ : (Fintype.card Δ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨E' 0⟩).ne'
  rw [← w266787 (h.1.w966344 (w240671 E E')) (A := fun ω => E ω = c) (h.1.comp (·.1 = c)) (s := Finset.univ)
    fun _ _ => Finset.mem_univ _,
    Finset.sum_congr rfl fun z _ => (w262259 fun ω => and_comm.trans Prod.ext_iff.symm).trans (h.2 (c, z)),
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul, mul_one_div,
    div_mul_cancel_right₀ hΔ, one_div]

theorem w949131 [Fintype Γ] [Fintype Δ] {E : w131897 → Γ} {E' : w131897 → Δ} (h : w369767 (v908891 E E')) : w369767 E' :=
  w812984 (w523873 h (Equiv.prodComm Γ Δ))
end w063112

theorem w250976 [Fintype Γ] [Fintype Δ] {E : w131897 → Γ} {E' : w131897 → Δ} :
    w369767 (v908891 E E') ↔ w369767 E ∧ w369767 E' ∧ Indep E E' := by
  have card : (1 : ℝ) / Fintype.card (Γ × Δ) = 1 / Fintype.card Γ * (1 / Fintype.card Δ) := by
    rw [Fintype.card_prod, Nat.cast_mul, one_div_mul_one_div]
  constructor
  · intro h
    have h₁ := w063112.w812984 h
    have h₂ := w063112.w949131 h
    refine ⟨h₁, h₂, h₁.1, h₂.1, fun c z => ?_⟩
    rw [h₁.2, h₂.2, ← card, ← h.2 (c, z)]
    exact w063112.w262259 fun ω => (Prod.mk_inj).symm
  · rintro ⟨h₁, h₂, h⟩
    refine ⟨h₁.1.v908891 h₂.1, fun c => ?_⟩
    rw [card, ← h₁.2 c.1, ← h₂.2 c.2, ← h.2.2]
    exact w063112.w262259 fun ω => Prod.ext_iff

theorem w834876 {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} [∀ α, Fintype (Γ α)]
    {E : ∀ α, w131897 → Γ α} : w369767 (fun ω α => E α ω) ↔ (∀ α, w369767 (E α)) ∧ w380137 E := by
  have card : (1 : ℝ) / Fintype.card (∀ α, Γ α) = ∏ α, (1 : ℝ) / Fintype.card (Γ α) := by simp
  constructor
  · intro h
    have h₁ : ∀ α, w369767 (E α) := fun α => w063112.w812984 (w063112.w523873 h (Equiv.piSplitAt α Γ))
    refine ⟨h₁, fun α => (h₁ α).1, fun c => ?_⟩
    rw [Finset.prod_congr rfl fun α _ => (h₁ α).2 (c α), ← card, ← h.2 c]
    exact w063112.w262259 fun ω => funext_iff.symm
  · rintro ⟨h₁, h⟩
    refine ⟨Loc.v361912 h.1, fun c => ?_⟩
    rw [card, ← Finset.prod_congr rfl fun α _ => (h₁ α).2 (c α), ← h.2]
    exact w063112.w262259 fun ω => funext_iff

theorem Indep.symm {Z : w131897 → Γ} {Z' : w131897 → Δ} (h : Indep Z Z') : Indep Z' Z :=
  ⟨h.2.1, h.1, fun z c => by rw [mul_comm, ← h.2.2]; exact w063112.w262259 fun ω => and_comm⟩

theorem Indep.w205776 {Z : w131897 → Γ} {Z' : w131897 → Δ} (h : Indep Z Z') (g : w328301) : Indep (w205776 g Z) (w205776 g Z') := by
  refine ⟨h.1.w205776 g, h.2.1.w205776 g, fun c z => ?_⟩
  have e := w428642 g ((h.1.v908891 h.2.1).comp fun x => x.1 = c ∧ x.2 = z)
  have e₁ := w428642 g (h.1.comp (· = c))
  have e₂ := w428642 g (h.2.1.comp (· = z))
  exact e.trans ((h.2.2 c z).trans (congrArg₂ (· * ·) e₁ e₂).symm)

theorem Indep.mono {Γ' Δ' : Type} {Z : w131897 → Γ} {Z' : w131897 → Δ} {Y : w131897 → Γ'} {Y' : w131897 → Δ'} (h : Indep Z Z')
    (hY : w704569 Y Z) (hY' : w704569 Y' Z') : Indep Y Y' := by
  refine ⟨h.1.w966344 hY, h.2.1.w966344 hY', fun c z => ?_⟩
  obtain ⟨P, hP⟩ := w063112.w016047 (Z := Z) (A := fun ω => Y ω = c) fun ω ω' e => congrArg (· = c) (hY ω ω' e)
  obtain ⟨Q, hQ⟩ := w063112.w016047 (Z := Z') (A := fun ω => Y' ω = z) fun ω ω' e => congrArg (· = z) (hY' ω ω' e)
  rw [hP, hQ, ← w063112.w880111 h]
  exact w063112.w262259 fun ω => by rw [congrFun hP ω, congrFun hQ ω]

theorem w188743 {Z : w131897 → Γ} {Z' : w131897 → Δ} {I I' : Finset v642603} (h : DependsOn Z (I : Set v642603))
    (h' : DependsOn Z' (I' : Set v642603)) (hd : Disjoint I I') : Indep Z Z' :=
  ⟨⟨I, h⟩, ⟨I', h'⟩, fun c z => w063112.w473642 (w063112.w366782 h (w063112.w733382 Z (· = c)))
    (w063112.w366782 h' (w063112.w733382 Z' (· = z))) hd⟩

theorem Indep.v084743 {Z₁ : w131897 → Γ} {Z₂ : w131897 → Δ} {Z₃ : w131897 → Θ} (h : Indep Z₁ (v908891 Z₂ Z₃)) (h' : Indep Z₂ Z₃) :
    Indep (v908891 Z₁ Z₂) Z₃ ∧ Indep Z₂ (v908891 Z₁ Z₃) := by
  have all : ∀ a b c, v780494 (fun ω => Z₁ ω = a ∧ v908891 Z₂ Z₃ ω = (b, c)) =
      v780494 (fun ω => Z₁ ω = a) * (v780494 (fun ω => Z₂ ω = b) * v780494 fun ω => Z₃ ω = c) := fun a b c => by
    rw [h.2.2, ← h'.2.2]
    exact congrArg _ (w063112.w262259 fun ω => Prod.ext_iff)
  have h₂ := h.mono (w063112.w656511 Z₁) (w063112.w918754 Z₂ Z₃)
  have h₃ := h.mono (w063112.w656511 Z₁) (w063112.w240671 Z₂ Z₃)
  refine ⟨⟨h.1.v908891 h'.1, h'.2.1, fun ⟨a, b⟩ c => ?_⟩, h'.1, h.1.v908891 h'.2.1, fun b ⟨a, c⟩ => ?_⟩
  · simp only [Prod.mk.injEq] at all ⊢
    rw [h₂.2.2, mul_assoc, ← all]
    exact w063112.w262259 fun ω => and_assoc
  · simp only [Prod.mk.injEq] at all ⊢
    rw [h₃.2.2, mul_left_comm, ← all]
    exact w063112.w262259 fun ω => and_left_comm

theorem Indep.w381272 [Fintype Γ] {E : w131897 → Γ} {Z : w131897 → Δ} (hE : w369767 E) (h : Indep E Z) (e : Δ → Γ ≃ Γ) :
    w369767 (fun ω => e (Z ω) (E ω)) ∧ Indep (fun ω => e (Z ω) (E ω)) Z := by
  have loc : Loc fun ω => e (Z ω) (E ω) := (h.1.v908891 h.2.1).comp fun x => e x.2 x.1
  have w802733 : ∀ c z, v780494 (fun ω => e (Z ω) (E ω) = c ∧ Z ω = z) = 1 / Fintype.card Γ * v780494 fun ω => Z ω = z := by
    intro c z
    rw [← hE.2 ((e z).symm c), ← h.2.2]
    exact w063112.w262259 fun ω => and_congr_left fun hz => by rw [hz, Equiv.eq_symm_apply]
  have w405995 : w369767 fun ω => e (Z ω) (E ω) := by
    refine ⟨loc, fun c => ?_⟩
    obtain ⟨s, hs⟩ := w063112.w620169 h.2.1
    rw [← w063112.w266787 h.2.1 (A := fun ω => e (Z ω) (E ω) = c) (loc.comp (· = c)) fun ω _ => hs ω,
      Finset.sum_congr rfl fun z _ => (w063112.w262259 fun ω => and_comm).trans (w802733 c z),
      ← Finset.mul_sum, w063112.w710407 h.2.1 hs, mul_one]
  exact ⟨w405995, loc, h.2.1, fun c z => by rw [w802733, w405995.2]⟩

namespace w063112
theorem w902886 {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, w131897 → Γ α} {I : σ → Finset v642603}
    (h : ∀ α, DependsOn (Z α) (I α : Set v642603)) (hd : Pairwise fun α β => Disjoint (I α) (I β)) : w380137 Z := by
  classical
  refine ⟨fun α => ⟨I α, h α⟩, fun c => ?_⟩
  have key : ∀ s : Finset σ, v780494 (fun ω => ∀ α ∈ s, Z α ω = c α) = ∏ α ∈ s, v780494 fun ω => Z α ω = c α := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using w147101 fun _ => trivial
    | insert α s hα ih =>
      have dep : DependsOn (fun ω => ∀ β ∈ s, Z β ω = c β) ((s.biUnion I : Finset v642603) : Set v642603) :=
        fun ω ω' e => propext (forall₂_congr fun β hβ => by
          rw [h β fun n hn => e n (Finset.mem_biUnion.2 ⟨β, hβ, hn⟩)])
      rw [Finset.prod_insert hα, ← ih, ← w473642 (w366782 (h α) (w733382 _ (· = c α))) dep
        ((Finset.disjoint_biUnion_right ..).2 fun β hβ => hd fun e => hα (e ▸ hβ))]
      exact w262259 fun ω => Finset.forall_mem_insert ..
  simpa using key Finset.univ

theorem w846984 {Z : w131897 → Γ} (h : Loc Z) (g : w328301) : w294322 (w205776 g Z) Z := fun c => w428642 g (h.comp (· = c))

theorem w664926 [Fintype Γ] {E E' : w131897 → Γ} (h : w369767 E) (h' : w369767 E') : w294322 E E' :=
  fun c => (h.2 c).trans (h'.2 c).symm

theorem w083852 {Z Y : w131897 → Γ} {Z' Y' : w131897 → Δ} (h : Indep Z Z') (h' : Indep Y Y') (l : w294322 Z Y)
    (l' : w294322 Z' Y') : w294322 (v908891 Z Z') (v908891 Y Y') := fun ⟨c, z⟩ => by
  simp only [Prod.mk.injEq]
  rw [h.2.2, h'.2.2, l, l']
end w063112

end w357961.w080701
