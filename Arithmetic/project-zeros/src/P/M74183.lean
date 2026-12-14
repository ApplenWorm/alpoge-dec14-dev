module

public import P.M17797

@[expose] public section

open MeasureTheory

namespace w357961.w080701

variable {Γ Δ Θ : Type}

theorem w824000 (I : Finset v642603) : w369767 (w886509 I) := ⟨w063112.w977788 I, fun c => by
  rw [← w063112.w629870 I c, MeasureTheory.map_measureReal_apply
    (w063112.w357407 I) (measurableSet_singleton c)]; rfl⟩

theorem w369767.w205776 [Fintype Γ] {E : w131897 → Γ} (h : w369767 E) (g : w328301) : w369767 (w205776 g E) :=
  ⟨Loc.w205776 h.1 g, fun c => h.2 c ▸ w428642 g (Loc.comp h.1 (· = c))⟩

theorem w369767.comp [Fintype Γ] [Fintype Δ] {E : w131897 → Γ} (h : w369767 E) {f : Γ → Δ} (hf : v527728 f) :
    w369767 (f ∘ E) := by
  classical
  refine ⟨Loc.comp h.1 f, fun c => ?_⟩
  have hc : (Nat.card {a // f a = c} : ℝ) * Fintype.card Δ = Fintype.card Γ := mod_cast hf c
  have : Nonempty Γ := ⟨E (Classical.arbitrary w131897)⟩; have : Nonempty Δ := ⟨c⟩
  rw [Function.comp_def, w063112.w744597 h.1 (f · = c) (s := .univ) (by simp)]
  simp [h.2, Nat.card_eq_fintype_card, Fintype.card_subtype] at hc ⊢
  field_simp; linarith

theorem w546029 [Fintype Γ] [Fintype Δ] (e : Γ ≃ Δ) : v527728 e := fun c => by
  simp [Nat.card_eq_fintype_card, Fintype.card_congr e, ← e.eq_symm_apply]

theorem w904530 [Fintype Γ] [Fintype Δ] [AddCommGroup Γ] [AddCommGroup Δ] (f : Γ →+ Δ)
    (hf : Function.Surjective f) : v527728 f := fun c => by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.card_univ (α := Γ),
    Finset.card_eq_sum_card_fiberwise (f := f) (s := .univ) (t := .univ) (by simp),
    Finset.sum_congr rfl fun d _ => AddMonoidHom.card_fiber_eq_of_mem_range f (hf d) (hf c)]
  simp [mul_comm]

namespace w063112

theorem w523873 [Fintype Γ] [Fintype Δ] {E : w131897 → Γ} (h : w369767 E) (e : Γ ≃ Δ) :
    w369767 fun ω => e (E ω) := w369767.comp h (w546029 e)

theorem w880111 {Z : w131897 → Γ} {Z' : w131897 → Δ} (h : Indep Z Z') (P : Γ → Prop) (Q : Δ → Prop) :
    v780494 (fun ω => P (Z ω) ∧ Q (Z' ω)) = v780494 (fun ω => P (Z ω)) * v780494 fun ω => Q (Z' ω) := by
  classical
  obtain ⟨⟨s, hs⟩, ⟨t, ht⟩⟩ := And.intro (w620169 h.1) (w620169 h.2.1)
  change (v780494 fun ω => P (v908891 Z Z' ω).1 ∧ Q (v908891 Z Z' ω).2) = _
  rw [w744597 (Loc.v908891 h.1 h.2.1) (fun x => P x.1 ∧ Q x.2) (s := s ×ˢ t)
    (fun ω => Finset.mem_product.2 ⟨hs ω, ht ω⟩), w744597 h.1 P hs, w744597 h.2.1 Q ht,
    Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_congr (by ext; simp [and_and_and_comm]) fun x _ => ?_
  rw [← h.2.2]; exact w262259 fun ω => Prod.ext_iff

theorem w656511 (Z : w131897 → Γ) : w704569 Z Z := fun _ _ h => h

theorem w918754 (Z : w131897 → Γ) (Z' : w131897 → Δ) : w704569 Z (v908891 Z Z') :=
  fun _ _ h => congrArg Prod.fst h

theorem w240671 (Z : w131897 → Γ) (Z' : w131897 → Δ) : w704569 Z' (v908891 Z Z') :=
  fun _ _ h => congrArg Prod.snd h

theorem w812984 [Fintype Γ] [Fintype Δ] {E : w131897 → Γ} {E' : w131897 → Δ} (h : w369767 (v908891 E E')) :
    w369767 E := w369767.comp h (f := Prod.fst) fun c => by
  rw [Nat.card_congr (⟨fun a => a.1.2, fun d => ⟨(c, d), rfl⟩, by rintro ⟨⟨_, _⟩, rfl⟩; rfl,
    fun _ => rfl⟩ : {a : Γ × Δ // a.1 = c} ≃ Δ), Nat.card_eq_fintype_card, Fintype.card_prod,
    mul_comm]

theorem w949131 [Fintype Γ] [Fintype Δ] {E : w131897 → Γ} {E' : w131897 → Δ} (h : w369767 (v908891 E E')) :
    w369767 E' := w812984 (E' := E) (w523873 h (Equiv.prodComm Γ Δ))

end w063112

theorem w250976 [Fintype Γ] [Fintype Δ] {E : w131897 → Γ} {E' : w131897 → Δ} :
    w369767 (v908891 E E') ↔ w369767 E ∧ w369767 E' ∧ Indep E E' := by
  have hcard : (1 : ℝ) / Fintype.card (Γ × Δ) = 1 / Fintype.card Γ * (1 / Fintype.card Δ) := by
    rw [Fintype.card_prod, Nat.cast_mul, one_div_mul_one_div]
  have w016424 (c : Γ) (z : Δ) : (v780494 fun ω => v908891 E E' ω = (c, z)) =
      v780494 fun ω => E ω = c ∧ E' ω = z := w063112.w262259 fun _ => Prod.ext_iff
  refine ⟨fun h => ?_, fun ⟨h₁, h₂, _, _, hind⟩ => ⟨Loc.v908891 h₁.1 h₂.1, fun a => ?_⟩⟩
  · obtain ⟨h₁, h₂⟩ := And.intro (w063112.w812984 h) (w063112.w949131 h)
    exact ⟨h₁, h₂, h₁.1, h₂.1, fun c z => by rw [← w016424, h.2 (c, z), h₁.2 c, h₂.2 z, hcard]⟩
  · rw [w016424, hind a.1 a.2, h₁.2, h₂.2, hcard]

theorem w834876 {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} [∀ α, Fintype (Γ α)]
    {E : ∀ α, w131897 → Γ α} : w369767 (fun ω α => E α ω) ↔ (∀ α, w369767 (E α)) ∧ w380137 E := by
  have w016424 (c : (α : σ) → Γ α) : (v780494 fun ω => (fun α => E α ω) = c) =
      v780494 fun ω => ∀ α, E α ω = c α := w063112.w262259 fun _ => funext_iff
  have hcard : (1 : ℝ) / Fintype.card ((α : σ) → Γ α) = ∏ α, (1 : ℝ) / Fintype.card (Γ α) := by
    rw [Fintype.card_pi, Nat.cast_prod, Finset.prod_div_distrib, Finset.prod_const_one]
  refine ⟨fun h => ?_, fun ⟨hE, _, hind⟩ => ⟨Loc.v361912 fun α => (hE α).1, fun c => ?_⟩⟩
  · have hE : ∀ α, w369767 (E α) := fun α =>
      w063112.w812984 (E' := fun ω (j : {j // j ≠ α}) => E j ω)
        (w063112.w523873 h (Equiv.piSplitAt α Γ))
    refine ⟨hE, fun α => (hE α).1, fun c => ?_⟩
    rw [← w016424, h.2 c, hcard]
    exact Finset.prod_congr rfl fun α _ => ((hE α).2 (c α)).symm
  · rw [w016424, hind c, hcard]
    exact Finset.prod_congr rfl fun α _ => (hE α).2 (c α)

theorem Indep.symm {Z : w131897 → Γ} {Z' : w131897 → Δ} (h : Indep Z Z') : Indep Z' Z :=
  ⟨h.2.1, h.1, fun z c => by rw [w063112.w262259 fun _ => and_comm, h.2.2 c z, mul_comm]⟩

theorem Indep.w205776 {Z : w131897 → Γ} {Z' : w131897 → Δ} (h : Indep Z Z') (g : w328301) :
    Indep (w205776 g Z) (w205776 g Z') :=
  ⟨Loc.w205776 h.1 g, Loc.w205776 h.2.1 g, fun c z => (w428642 g (Loc.comp (Loc.v908891 h.1 h.2.1) fun a =>
    a.1 = c ∧ a.2 = z)).trans ((h.2.2 c z).trans (congrArg₂ (· * ·)
      (w428642 g (Loc.comp h.1 (· = c))).symm (w428642 g (Loc.comp h.2.1 (· = z))).symm))⟩

theorem Indep.mono {Γ' Δ' : Type} {Z : w131897 → Γ} {Z' : w131897 → Δ} {Y : w131897 → Γ'} {Y' : w131897 → Δ'}
    (h : Indep Z Z') (hY : w704569 Y Z) (hY' : w704569 Y' Z') : Indep Y Y' := by
  refine ⟨Loc.w966344 h.1 hY, Loc.w966344 h.2.1 hY', fun c z => ?_⟩
  obtain ⟨P, hP⟩ := w063112.w016047 (A := (Y · = c)) fun ω ω' hω =>
    congrArg (· = c) (hY ω ω' hω)
  obtain ⟨Q, hQ⟩ := w063112.w016047 (A := (Y' · = z)) fun ω ω' hω =>
    congrArg (· = z) (hY' ω ω' hω)
  rw [hP, hQ, ← w063112.w880111 h P Q]
  exact w063112.w262259 fun ω => by rw [congrFun hP ω, congrFun hQ ω]

theorem w188743 {Z : w131897 → Γ} {Z' : w131897 → Δ} {I I' : Finset v642603}
    (h : DependsOn Z (I : Set v642603)) (h' : DependsOn Z' (I' : Set v642603)) (hd : Disjoint I I') :
    Indep Z Z' := ⟨⟨I, h⟩, ⟨I', h'⟩, fun c z => w063112.w473642
    (w063112.w366782 h (w063112.w733382 Z (· = c)))
    (w063112.w366782 h' (w063112.w733382 Z' (· = z))) hd⟩

theorem Indep.v084743 {Z₁ : w131897 → Γ} {Z₂ : w131897 → Δ} {Z₃ : w131897 → Θ} (h : Indep Z₁ (v908891 Z₂ Z₃))
    (h' : Indep Z₂ Z₃) : Indep (v908891 Z₁ Z₂) Z₃ ∧ Indep Z₂ (v908891 Z₁ Z₃) := by
  have e₁ := fun a b c => h.2.2 a (b, c)
  have e₂ := (Indep.mono h (w063112.w656511 Z₁) (w063112.w918754 Z₂ Z₃)).2.2
  have e₃ := (Indep.mono h (w063112.w656511 Z₁) (w063112.w240671 Z₂ Z₃)).2.2
  simp only [v908891, Prod.mk.injEq] at e₁ e₂ e₃
  refine ⟨⟨Loc.v908891 h.1 h'.1, h'.2.1, fun ⟨a, b⟩ c => ?_⟩,
    ⟨h'.1, Loc.v908891 h.1 h'.2.1, fun b ⟨a, c⟩ => ?_⟩⟩ <;>
    simp only [v908891, Prod.mk.injEq]
  · rw [e₂, mul_assoc, ← h'.2.2 b c, ← e₁]; exact w063112.w262259 fun _ => and_assoc
  · rw [e₃, mul_left_comm, ← h'.2.2 b c, ← e₁]
    exact w063112.w262259 fun _ => and_left_comm

theorem Indep.w381272 [Fintype Γ] {E : w131897 → Γ} {Z : w131897 → Δ} (hE : w369767 E) (h : Indep E Z)
    (e : Δ → Γ ≃ Γ) : w369767 (fun ω => e (Z ω) (E ω)) ∧ Indep (fun ω => e (Z ω) (E ω)) Z := by
  have hF : Loc fun ω => e (Z ω) (E ω) := Loc.comp (Loc.v908891 hE.1 h.2.1) fun p => e p.2 p.1
  have meet : ∀ c z, (v780494 fun ω => e (Z ω) (E ω) = c ∧ Z ω = z) =
      1 / Fintype.card Γ * v780494 fun ω => Z ω = z := fun c z => by
    rw [← hE.2 ((e z).symm c), ← h.2.2]
    exact w063112.w262259 fun ω => and_congr_left fun hz => by
      rw [hz, Equiv.eq_symm_apply]
  obtain ⟨s, hs⟩ := w063112.w620169 h.2.1
  have w405995 : ∀ c, (v780494 fun ω => e (Z ω) (E ω) = c) = 1 / Fintype.card Γ := fun c => by
    rw [← w063112.w266787 (A := fun ω => e (Z ω) (E ω) = c) h.2.1 (Loc.comp hF (· = c))
      fun ω _ => hs ω, Finset.sum_congr rfl fun z _ => (w063112.w262259 fun _ =>
        and_comm).trans (meet c z), ← Finset.mul_sum, w063112.w710407 h.2.1 hs, mul_one]
  exact ⟨⟨hF, w405995⟩, hF, h.2.1, fun c z => by rw [meet c z, w405995]⟩

namespace w063112

private theorem w036289 {σ : Type} {A : σ → w131897 → Prop} {I : σ → Finset v642603}
    (h : ∀ α, DependsOn (A α) (I α : Set v642603)) (hd : Pairwise fun α β => Disjoint (I α) (I β))
    (s : Finset σ) : v780494 (fun ω => ∀ α ∈ s, A α ω) = ∏ α ∈ s, v780494 (A α) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w147101 (A := fun _ => True) fun _ => trivial
  | insert a s ha ih =>
    have hs : DependsOn (fun ω => ∀ α ∈ s, A α ω) ((s.biUnion I : Finset v642603) : Set v642603) :=
      fun x y hxy => propext (forall₂_congr fun α hα => Iff.of_eq ((h α) fun i hi =>
        hxy i (Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨α, hα, hi⟩))))
    rw [Finset.prod_insert ha, ← ih, ← w473642 (h a) hs
      ((Finset.disjoint_biUnion_right _ _ _).2 fun b hb => hd fun e => ha (e ▸ hb))]
    exact w262259 fun ω => by simp

theorem w902886 {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, w131897 → Γ α}
    {I : σ → Finset v642603} (h : ∀ α, DependsOn (Z α) (I α : Set v642603))
    (hd : Pairwise fun α β => Disjoint (I α) (I β)) : w380137 Z :=
  ⟨fun α => ⟨I α, h α⟩, fun c => (w262259 fun _ => by simp).trans (w036289
    (A := fun α ω => Z α ω = c α) (fun α => w366782 (h α) (w733382 (Z α) (· = c α)))
    hd _)⟩

theorem w846984 {Z : w131897 → Γ} (h : Loc Z) (g : w328301) : w294322 (w205776 g Z) Z :=
  fun c => w428642 g (Loc.comp h (· = c))

theorem w664926 [Fintype Γ] {E E' : w131897 → Γ} (h : w369767 E) (h' : w369767 E') :
    w294322 E E' := fun c => (h.2 c).trans (h'.2 c).symm

theorem w083852 {Z Y : w131897 → Γ} {Z' Y' : w131897 → Δ} (h : Indep Z Z') (h' : Indep Y Y')
    (l : w294322 Z Y) (l' : w294322 Z' Y') : w294322 (v908891 Z Z') (v908891 Y Y') := fun ⟨a, b⟩ => by
  simp only [v908891, Prod.mk.injEq]; rw [h.2.2 a b, h'.2.2 a b, l a, l' b]

end w063112

end w357961.w080701
