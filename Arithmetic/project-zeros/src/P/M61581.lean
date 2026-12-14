module

public import Mathlib

@[expose] public section

open Finset
namespace w357961.v174784.w631040

variable {X X' Z Z' G : Type*} [DecidableEq Z] [DecidableEq Z']

private theorem w830972 {s : Finset X} {f : X → Z} {f' : X → Z'}
    (h : ∀ a ∈ s, ∀ b ∈ s, f' a = f' b → f a = f b) : #(s.image f) ≤ #(s.image f') :=
  calc #(s.image f) = #((s.image fun a => (f a, f' a)).image Prod.fst) := by rw [image_image]; rfl
    _ ≤ #(s.image fun a => (f a, f' a)) := card_image_le
    _ = #((s.image fun a => (f a, f' a)).image Prod.snd) := by
      refine (card_image_of_injOn ?_).symm
      simp only [Set.InjOn, coe_image, Set.mem_image, mem_coe, forall_exists_index, and_imp]
      rintro _ a ha rfl _ b hb rfl (e : f' a = f' b)
      rw [h a ha b hb e, e]
    _ = #(s.image f') := by rw [image_image]; rfl

theorem w401087 {s : Finset X} {f : X → Z} {f' : X → Z'}
    (h : ∀ a ∈ s, ∀ b ∈ s, f a = f b ↔ f' a = f' b) :
    #(s.image f) = #(s.image f') :=
  (w830972 fun a ha b hb => (h a ha b hb).2).antisymm
    (w830972 fun a ha b hb => (h a ha b hb).1)

variable [Fintype X] [Group G] [MulAction G X]

def v306242 (G : Type*) [Group G] [MulAction G X] (L : X → Z) : Prop :=
  ∀ (g : G) ω ω', L (g • ω) = L (g • ω') ↔ L ω = L ω'

def v288850 (L L' : X → Z) (z : Z) : Finset Z := image L {ω | L' ω = z}

theorem w580692 {L L' : X → Z} (hL : v306242 G L) (hL' : v306242 G L') (g : G)
    (ω : X) : #(v288850 L L' (L' (g • ω))) = #(v288850 L L' (L' ω)) := by
  classical
  have : ({η | L' η = L' (g • ω)} : Finset X) = image (g • ·) {η | L' η = L' ω} := by
    ext η
    simp only [mem_filter, mem_univ, true_and, mem_image]
    refine ⟨fun e => ⟨g⁻¹ • η, ?_, smul_inv_smul g η⟩, ?_⟩
    · rwa [← hL' g, smul_inv_smul]
    · rintro ⟨η, e, rfl⟩
      exact (hL' g η ω).2 e
  unfold v288850
  rw [this, image_image]
  exact w401087 fun a _ b _ => hL g a b

omit [Group G] [MulAction G X] in
theorem w449373 {L L' : X → Z} (h : ∀ ω ω', L ω = L ω' → L' ω = L' ω') :
    #(univ.image L) = ∑ z ∈ univ.image L', #(v288850 L L' z) := by
  rw [← card_biUnion]
  · congr 1
    ext x
    simp only [v288850, mem_image, mem_biUnion, mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨a, e⟩ => ⟨_, ⟨a, rfl⟩, a, rfl, e⟩, fun ⟨_, _, b, _, e⟩ => ⟨b, e⟩⟩
  · intro z _ z' _ hz
    simp only [v288850, disjoint_left, mem_image, mem_filter, mem_univ, true_and]
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, e⟩
    exact hz (ha ▸ hb ▸ h _ _ e.symm)

omit [DecidableEq Z] in
theorem w285382 (s : Finset Z) : ∃ φ : Z → ℕ, Set.InjOn φ s ∧ ∀ z ∈ s, φ z < #s := by
  classical
  refine ⟨fun z => if h : z ∈ s then (s.equivFin ⟨z, h⟩ : ℕ) else 0, fun a ha b hb e => ?_,
    fun z hz => by simp [hz]⟩
  simp only [mem_coe.1 ha, mem_coe.1 hb, dite_true] at e
  exact congrArg Subtype.val (s.equivFin.injective (Fin.ext e))

variable [MulAction.IsPretransitive G X] [Nonempty X]

theorem w035433 {L L' : X → Z} (hL : v306242 G L) (hL' : v306242 G L')
    (h : ∀ ω ω', L ω = L ω' → L' ω = L' ω') :
    ∃ (n : ℕ) (f : X → Fin n), #(univ.image L) = n * #(univ.image L') ∧
      ∀ ω ω', L ω = L ω' ↔ L' ω = L' ω' ∧ f ω = f ω' := by
  obtain ⟨w644953⟩ := ‹Nonempty X›
  choose φ hφ w017356 using fun z => w285382 (v288850 L L' z)
  have hn ω : #(v288850 L L' (L' ω)) = #(v288850 L L' (L' w644953)) := by
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G w644953 ω
    exact w580692 hL hL' g w644953
  have mem ω ω' (e : L' ω = L' ω') : L ω ∈ v288850 L L' (L' ω') :=
    mem_image_of_mem L (by simpa using e)
  refine ⟨_, fun ω => ⟨φ (L' ω) (L ω), (w017356 _ _ (mem ω ω rfl)).trans_eq (hn ω)⟩,
    (w449373 h).trans ((sum_const_nat fun z hz => ?_).trans (mul_comm _ _)),
    fun ω ω' => ?_⟩
  · obtain ⟨ω, -, rfl⟩ := mem_image.1 hz
    exact hn ω
  simp only [Fin.mk.injEq]
  refine ⟨fun e => ⟨h _ _ e, by rw [e, h _ _ e]⟩, fun ⟨e', e⟩ => ?_⟩
  rw [e'] at e
  exact hφ _ (mem ω ω' e') (mem ω' ω' rfl) e

theorem w911203 {q : ℕ} (L : Fin (q + 1) → X → Z) (hL : ∀ m, v306242 G (L m))
    (h : ∀ (i : Fin q) ω ω', L i.castSucc ω = L i.castSucc ω' → L i.succ ω = L i.succ ω')
    (h0 : Function.Injective (L 0)) (hq : ∀ ω ω', L (Fin.last q) ω = L (Fin.last q) ω') :
    ∃ (n : Fin q → ℕ) (e : X ≃ ∀ i, Fin (n i)),
      (∀ i, #(univ.image (L i.castSucc)) = n i * #(univ.image (L i.succ))) ∧
      ∀ m ω ω', L m ω = L m ω' ↔ ∀ i : Fin q, m ≤ i.castSucc → e ω i = e ω' i := by
  choose n f hcard hiff using fun i : Fin q => w035433 (hL i.castSucc) (hL i.succ) (h i)
  have key {i j : Fin q} : i.castSucc ≤ j.castSucc ↔ j = i ∨ i.succ ≤ j.castSucc := by
    simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ, Fin.ext_iff]
    omega
  have w833458 m ω ω' : L m ω = L m ω' ↔ ∀ i : Fin q, m ≤ i.castSucc → f i ω = f i ω' := by
    induction m using Fin.reverseInduction generalizing ω ω' with
    | last => exact iff_of_true (hq ω ω') fun i hi => absurd hi (not_le.2 (Fin.castSucc_lt_last i))
    | cast i ih =>
      simp [hiff, ih, key, or_imp, forall_and, and_comm]
  have hc m : #(univ.image (L m)) = ∏ i ∈ univ.filter (fun i : Fin q => m ≤ i.castSucc), n i := by
    induction m using Fin.reverseInduction with
    | last =>
      obtain ⟨w644953⟩ := ‹Nonempty X›
      rw [filter_false_of_mem fun i _ => (Fin.castSucc_lt_last i).not_ge, prod_empty, card_eq_one]
      exact ⟨_, eq_singleton_iff_unique_mem.2
        ⟨mem_image_of_mem _ (mem_univ w644953), by simpa using (hq · w644953)⟩⟩
    | cast i ih =>
      rw [hcard, ih, show univ.filter (fun j : Fin q => i.castSucc ≤ j.castSucc) =
        insert i (univ.filter fun j => i.succ ≤ j.castSucc) by ext j; simp [key],
        prod_insert (by simp [Fin.le_def])]
  have inj : Function.Injective fun ω (i : Fin q) => f i ω := fun ω ω' e =>
    h0 ((w833458 0 ω ω').2 fun i _ => congrFun e i)
  have bij := (Fintype.bijective_iff_injective_and_card _).2 ⟨inj, by
    rw [← card_univ, ← card_image_of_injective univ h0, hc 0,
      filter_true_of_mem fun i _ => Fin.zero_le _, Fintype.card_pi]
    simp⟩
  exact ⟨n, Equiv.ofBijective _ bij, hcard, w833458⟩

end w357961.v174784.w631040
