import P.M81612

set_option autoImplicit false
noncomputable section
namespace w399838.B.w529675
open Set Pointwise
variable {G A ι : Type} [Group G] {Λ Γ H : Subgroup G} {T T' : Finset G} {j j' δ m : ℕ}

theorem w550552 (h : ∀ γ ∈ Λ, ∃ t ∈ T, t⁻¹ * γ ∈ Γ) : ∃ (Q : Type) (_ : Fintype Q) (o : Q → G), Fintype.card Q ≤ T.card ∧
    (Γ.subgroupOf Λ).index = Fintype.card Q ∧ (∀ q, o q ∈ Λ) ∧ (∀ μ ∈ Λ, ∃ q, (o q)⁻¹ * μ ∈ Γ) ∧ ∀ q q', (o q)⁻¹ * o q' ∈ Γ → q = q' := by
  have k : ∀ q q' : Λ ⧸ Γ.subgroupOf Λ, (q.out.1)⁻¹ * q'.out.1 ∈ Γ → q = q' := fun q q' e =>
    (QuotientGroup.out_eq' q).symm.trans ((QuotientGroup.eq.2 (by exact e)).trans (QuotientGroup.out_eq' q'))
  choose t t1 t2 using fun q : Λ ⧸ Γ.subgroupOf Λ => h _ q.out.2
  have i : Function.Injective fun q => (⟨t q, t1 q⟩ : T) := fun q q' e => k q q' (by
    have := mul_mem (inv_mem (t2 q)) (t2 q')
    rwa [← show t q = t q' from congrArg Subtype.val e, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at this)
  let _ := Fintype.ofInjective _ i
  exact ⟨_, inferInstance, fun q : Λ ⧸ Γ.subgroupOf Λ => q.out.1, (Fintype.card_le_of_injective _ i).trans_eq (Fintype.card_coe T),
    Nat.card_eq_fintype_card, fun q => q.out.2, fun μ u => ⟨QuotientGroup.mk ⟨μ, u⟩, (QuotientGroup.eq.1
      (QuotientGroup.out_eq' (QuotientGroup.mk ⟨μ, u⟩ : Λ ⧸ Γ.subgroupOf Λ)) :)⟩, k⟩
theorem w938532 (a : Γ ≤ H) (b : Λ ≤ H) (n : ∀ γ ∈ H, ∀ β ∈ Λ, γ * β * γ⁻¹ ∈ Λ) :
    ∃ P, Γ ≤ P ∧ Λ ≤ P ∧ P ≤ H ∧ ∀ μ ∈ P, ∃ β ∈ Λ, ∃ γ ∈ Γ, μ = β * γ :=
  ⟨⟨⟨⟨{μ | ∃ β ∈ Λ, ∃ γ ∈ Γ, μ = β * γ}, by
      rintro _ _ ⟨β, u, γ, v, rfl⟩ ⟨β', u', γ', v', rfl⟩
      exact ⟨_, mul_mem u (n γ (a v) β' u'), _, mul_mem v v', by group⟩⟩, 1, one_mem _, 1, one_mem _, (one_mul 1).symm⟩, by
      rintro _ ⟨β, u, γ, v, rfl⟩
      exact ⟨_, n _ (a (inv_mem v)) _ (inv_mem u), _, inv_mem v, by group⟩⟩,
    fun γ v => ⟨1, one_mem _, γ, v, (one_mul γ).symm⟩, fun β u => ⟨β, u, 1, one_mem _, (mul_one β).symm⟩, by
      rintro _ ⟨β, u, γ, v, rfl⟩
      exact mul_mem (b u) (a v), fun _ => id⟩
def w219245 [Fintype ι] (f : ι → Set A) (m : ℕ) : Set A := ⋃ B ∈ (Finset.univ : Finset ι).powersetCard m, ⋂₀ (f '' (B : Set ι))
theorem w861238 [Fintype ι] {f : ι → Set A} {x : A} : x ∈ w219245 f m ↔ ∃ B : Finset ι, B.card = m ∧ ∀ i ∈ B, x ∈ f i := by simp [w219245]
theorem w683646 [Fintype ι] {f : ι → Set A} {x x' : A} (R : ι → ι → Prop) (a : ∀ i, x ∈ f i → ∃ i', R i i' ∧ x' ∈ f i')
    (b : ∀ i₁ i₂ i', R i₁ i' → R i₂ i' → i₁ = i₂) (h : x ∈ w219245 f m) : x' ∈ w219245 f m := by
  classical
  obtain ⟨B, rfl, k⟩ := w861238.1 h
  choose! φ p q using a
  exact w861238.2 ⟨B.image φ, Finset.card_image_of_injOn fun i u i' v e => b _ _ _ (p i (k i u)) (e ▸ p i' (k i' v)),
    Finset.forall_mem_image.2 fun i u => q i (k i u)⟩
variable [MulAction G A] {C C' C₁ S S' S₁ : Set A → Prop} {K K' K₁ : ℕ → Set A → Prop} {V W Y Z y : Set A}
theorem w548684 (l : Γ ≤ Λ) : w557745 Γ W ⊆ w557745 Λ W := fun _ ⟨γ, a, b⟩ => ⟨γ, l a, b⟩
namespace w297251
variable (q : w297251 Λ T j C C' S S' K K')
include q
theorem w001829 (s : Finset ι) {f : ι → Set A} (h : ∀ i ∈ s, C (f i)) :
    C (⋃ i ∈ s, f i) ∧ ∀ W, w508236 C W → W ⊆ ⋃ i ∈ s, f i → ∃ i ∈ s, W ⊆ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simpa using q.emp, fun W w l => absurd (by simpa using l) w.2.1.ne_empty⟩
  | insert a s _ i =>
    obtain ⟨c, k⟩ := i fun i m => h i (Finset.mem_insert_of_mem m)
    have m := Finset.mem_insert_self a s
    rw [Finset.set_biUnion_insert]
    exact ⟨q.un _ _ (h a m) c, fun W w l => (w.2.2 _ _ (h a m) c l).elim (fun l => ⟨a, m, l⟩) fun l =>
      (k W w l).imp fun _ u => ⟨Finset.mem_insert_of_mem u.1, u.2⟩⟩
theorem v939193 (w : w508236 C y) (c : w508236 C' Y) (l : y ⊆ Y) : ∃ u, w508236 C u ∧ y ⊆ u ∧ w557745 Λ u = Y := by
  obtain ⟨u, a, rfl⟩ := q.v387518 c
  obtain ⟨t, m, g⟩ := q.w996693 w a.1 l
  exact ⟨_, q.w088739 (q.t t m) a, g, w207126 (q.t t m)⟩
theorem v159054 (w : w508236 C y) (c : w508236 C Y) (e : w557745 Λ y = w557745 Λ Y) : ∃ t ∈ T, y = t • Y := (q.w996693 w c.1 (w919389.trans_eq e)).imp fun t k =>
  ⟨k.1, k.2.antisymm (q.inj (q.w088739 (q.t t k.1) c) w.1 k.2 ((w207126 (q.t t k.1)).trans e.symm).subset)⟩
theorem lift (v : C' V) (o : v522024 C' S' V W) : ∃ y, v522024 C S V y ∧ w557745 Λ y = W := by
  obtain ⟨y, a, rfl⟩ := q.v387518 o.1
  exact ⟨y, ⟨a, w919389.trans o.2.1, fun W' b c d => q.w873941 a ▸ q.w873941 b ▸ o.2.2 _ (q.sbo b) (q.v269580 b a.1 c) ((w689640 d).trans (q.inv v))⟩, rfl⟩
theorem v540313 (w : w508236 C y) (l : IsLeast {Y | S Y ∧ y ⊆ Y} Z) : IsLeast {Y | S' Y ∧ w557745 Λ y ⊆ Y} (w557745 Λ Z) :=
  ⟨⟨(q.sp _).2 ⟨_, l.1.1, rfl⟩, w689640 l.1.2⟩, fun Y ⟨a, b⟩ => by
    obtain ⟨Y₀, c, rfl⟩ := (q.sp _).1 a
    obtain ⟨t, h, g⟩ := q.w996693 w (q.w537118 c).1 (w919389.trans b)
    exact (w689640 (l.2 ⟨(q.w537118 c).2 t (q.t t h), g⟩)).trans_eq (w207126 (q.t t h))⟩
theorem w044747 {f : ι → Set A} (k : ∀ i, K δ (f i)) {B : Finset ι} (n : 0 < B.card) : K δ (⋂₀ (f '' (B : Set ι))) :=
  q.w492569 ((Finset.card_pos.1 n).to_set.image _) (by rintro _ ⟨i, -, rfl⟩; exact k i)
theorem opt [Fintype ι] {f : ι → Set A} (k : ∀ i, K δ (f i)) (i₀ : ι) (o : v522024 C S (f i₀) y) (v : ∀ m, w557745 Λ (w219245 f m) ⊆ w219245 f m) :
    ∃ m, 0 < m ∧ m ≤ Fintype.card ι ∧ v522024 C' S' (w219245 f m) (w557745 Λ y) := by
  classical
  obtain ⟨B₀, b₀⟩ : ∃ B₀ : Finset ι, ∀ i, i ∈ B₀ ↔ y ⊆ f i := ⟨Finset.univ.filter (y ⊆ f ·), by simp⟩
  have n := Finset.card_pos.2 ⟨i₀, (b₀ _).2 o.2.1⟩
  refine ⟨B₀.card, n, B₀.card_le_univ, q.sbo o.1, (w689640 fun x h => w861238.2 ⟨B₀, rfl, fun i m => (b₀ i).1 m h⟩).trans (v _),
    fun Y c d e => ?_⟩
  obtain ⟨u, u1, g, rfl⟩ := q.v939193 o.1 c (w919389.trans d.1)
  obtain ⟨B, b, l⟩ := (q.w001829 _ fun B b => q.c.w484959 (q.w044747 k (n.trans_eq (Finset.mem_powersetCard.1 b).2.symm))).2 _ u1 (w919389.trans e)
  obtain rfl : B = B₀ := Finset.eq_of_subset_of_card_le (fun i h => (b₀ i).2 (g.trans (l.trans (sInter_subset_of_mem ⟨i, h, rfl⟩))))
    (Finset.mem_powersetCard.1 b).2.ge
  rw [q.w873941 o.1, q.w873941 u1]
  exact o.2.2 _ u1 ⟨g, fun z => d.2 (w689640 z)⟩ (l.trans (sInter_subset_of_mem ⟨i₀, (b₀ _).2 o.2.1, rfl⟩))
theorem comp (p : w297251 Γ T' j' C C₁ S S₁ K K₁) (w : w508236 C y) (le : Γ ≤ Λ) (z : ∀ Y, C₁ Y → Y ⊆ Z → w557745 Λ Y ⊆ Z)
    (h : Maximal (fun Y => w508236 C' Y ∧ Y ⊆ Z) (w557745 Λ y)) : Maximal (fun Y => w508236 C₁ Y ∧ Y ⊆ Z) (w557745 Γ y) :=
  ⟨⟨p.sbo w, (w548684 le).trans h.1.2⟩, fun Y c d => by
    obtain ⟨u, u1, g, rfl⟩ := p.v939193 w c.1 (w919389.trans d)
    exact w689640 (q.inj u1 w.1 g (h.2 ⟨q.sbo u1, (w689640 w919389).trans (z _ c.1.1 c.2)⟩ (w689640 g)))⟩
theorem w361913 {𝒪 : Set (Set A)} {U : ℕ → Set A} {c ω : ℕ}
    (a : ∀ W ∈ 𝒪, ∃ y, w508236 C y ∧ w557745 Γ y = W ∧ ∃ m ∈ Finset.Icc 1 c, v522024 C' S' (U m) (w557745 Λ y))
    (h : ∀ m ∈ Finset.Icc 1 c, {W | v522024 C' S' (U m) W}.Finite ∧ {W | v522024 C' S' (U m) W}.ncard ≤ ω) :
    𝒪.Finite ∧ 𝒪.ncard ≤ c * (T.card * ω) := by
  classical
  choose! f f1 f2 using fun W => q.v387518 (W := W)
  choose! s hs using fun m l => (h m l).1.exists_finset_coe
  have l : 𝒪 ⊆ (Finset.Icc 1 c).biUnion fun m => T.image₂ (fun t W => w557745 Γ (t • f W)) (s m) := fun W o => by
    obtain ⟨y, w, rfl, m, b, e⟩ := a W o
    obtain ⟨t, u, g⟩ := q.v159054 w (f1 _ e.1) (f2 _ e.1).symm
    exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨m, b, Finset.mem_image₂.2 ⟨t, u, _, (hs m b).ge e, congrArg _ g.symm⟩⟩)
  refine ⟨(Finset.finite_toSet _).subset l, ((ncard_le_ncard l).trans_eq (ncard_coe_finset _)).trans
    ((Finset.card_biUnion_le_card_mul _ _ (T.card * ω) fun m b => (Finset.card_image₂_le _ _ _).trans (Nat.mul_le_mul_left _ ?_)).trans_eq
      (by simp))⟩
  rw [← ncard_coe_finset, hs m b]
  exact (h m b).2
end w297251
end w399838.B.w529675
