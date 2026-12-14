module

public import P.M98568

@[expose] public section

noncomputable section
namespace w357961.w080701.w046331

variable {Γ Δ : Type}

theorem w947243 {I : Finset v642603} {ω ω' : w131897} : w253013 I ω ω' ↔ ∀ n ∈ I, ω n = ω' n :=
  ⟨fun h n hn => congrFun h ⟨n, hn⟩, fun h => funext fun n => h n.1 n.2⟩

theorem w741378 {I : Finset v642603} {ω ω' : w131897} : v187697 I ω ω' ↔ ∀ n ∉ I, ω n = ω' n :=
  ⟨fun h n hn => congrFun h ⟨n, hn⟩, fun h => funext fun n => h n.1 n.2⟩

theorem w674371 {g : Equiv.Perm w131897} {I : Finset v642603} : Renaming g I ↔
    (∀ ω, ∀ n ∉ I, g ω n = ω n) ∧ ∀ ω ω', (∀ n ∈ I, ω n = ω' n) → ∀ n ∈ I, g ω n = g ω' n := by
  simp only [Renaming, w947243, w741378]

theorem w514767 (g h : w328301) (Z : w131897 → Γ) : w205776 (g * h) Z = w205776 g (w205776 h Z) := rfl

theorem w708128 (Z : w131897 → Γ) : w205776 1 Z = Z := rfl

theorem w455801 (g : w328301) (Z : w131897 → Γ) : w205776 g⁻¹ (w205776 g Z) = Z := by
  rw [← w514767, inv_mul_cancel, w708128]

theorem w570000 (g : w328301) (Z : w131897 → Γ) (Z' : w131897 → Δ) : w205776 g (v908891 Z Z') = v908891 (w205776 g Z) (w205776 g Z') := rfl

theorem w948667 {Z : w131897 → Γ} {Z' : w131897 → Δ} (w512847 : w704569 Z Z') {g : w328301} (hg : w205776 g Z' = Z') :
    w205776 g Z = Z := funext fun ω => w512847 _ _ (congrFun hg ω)

theorem w945478 {Z : w131897 → Γ} {I : Finset v642603} (w512847 : DependsOn Z (I : Set v642603)) : w704569 Z (w886509 I) :=
  fun _ _ h => w512847 fun n hn => congrFun h ⟨n, hn⟩

theorem w866709 (I : Finset v642603) : DependsOn (w886509 I) (I : Set v642603) :=
  fun _ _ h => funext fun n => h n.1 n.2

theorem w601567 {Z : w131897 → Γ} {Z' : w131897 → Δ} (w512847 : w704569 Z Z') {I : Set v642603} (h : DependsOn Z' I) :
    DependsOn Z I := fun _ _ e => w512847 _ _ (h e)

theorem w020749 {Z : w131897 → Γ} {Z' : w131897 → Δ} {I I' : Finset v642603} (h : DependsOn Z (I : Set v642603))
    (h' : DependsOn Z' (I' : Set v642603)) : DependsOn (v908891 Z Z') ((I ∪ I' : Finset v642603) : Set v642603) :=
  fun _ _ e => Prod.ext (h fun n hn => e n (by simp [Finset.mem_coe.1 hn]))
    (h' fun n hn => e n (by simp [Finset.mem_coe.1 hn]))

theorem w771767 {g h : w328301} {I I' : Finset v642603} (hg : Renaming g.1 I) (hh : Renaming h.1 I')
    (hd : Disjoint I I') : g * h = h * g := by
  obtain ⟨g₁, g₂⟩ := w674371.1 hg
  obtain ⟨h₁, h₂⟩ := w674371.1 hh
  refine Subtype.ext (Equiv.ext fun ω => funext fun n => ?_)
  change g.1 (h.1 ω) n = h.1 (g.1 ω) n
  by_cases hn : n ∈ I
  · rw [h₁ _ n (Finset.disjoint_left.1 hd hn)]
    exact g₂ _ _ (fun m hm => h₁ _ m (Finset.disjoint_left.1 hd hm)) n hn
  · rw [g₁ _ n hn]
    by_cases hn' : n ∈ I'
    · exact (h₂ _ _ (fun m hm => g₁ _ m (Finset.disjoint_right.1 hd hm)) n hn').symm
    · rw [h₁ _ n hn', h₁ _ n hn', g₁ _ n hn]

def w906595 (Y Y' : v973332 v642603) (g : w328301) : Prop :=
  (∀ ω, Y (g.1 ω) ω) ∧ ∀ ω ω', Y' ω ω' → Y' (g.1 ω) (g.1 ω')

theorem w761394 {I : Finset v642603} {g : w328301} :
    w906595 (w253013 I) (v187697 I) g ↔ ∃ I', Renaming g.1 I' ∧ Disjoint I I' := by
  simp only [w906595, w947243, w741378]
  constructor
  · rintro ⟨k₁, k₂⟩
    obtain ⟨J, w513829⟩ := g.2
    obtain ⟨g₁, g₂⟩ := w674371.1 w513829
    refine ⟨J \ I, w674371.2 ⟨fun ω n hn => ?_, fun ω ω' e n hn => ?_⟩, Finset.disjoint_sdiff⟩
    · by_cases hI : n ∈ I
      · exact k₁ ω n hI
      · exact g₁ ω n fun hJ' => hn (Finset.mem_sdiff.2 ⟨hJ', hI⟩)
    · obtain ⟨w273250, hnI⟩ := Finset.mem_sdiff.1 hn
      let ω₁ : w131897 := fun m => if m ∈ I then ω' m else ω m
      have e₁ : g.1 ω n = g.1 ω₁ n := k₂ ω ω₁ (fun m hm => by simp [ω₁, hm]) n hnI
      have e₂ : g.1 ω₁ n = g.1 ω' n := g₂ ω₁ ω' (fun m hm => by
        by_cases hI : m ∈ I
        · simp [ω₁, hI]
        · simpa [ω₁, hI] using e m (Finset.mem_sdiff.2 ⟨hm, hI⟩)) n w273250
      exact e₁.trans e₂
  · rintro ⟨I', hI', hd⟩
    obtain ⟨g₁, g₂⟩ := w674371.1 hI'
    refine ⟨fun ω n hn => g₁ ω n (Finset.disjoint_left.1 hd hn), fun ω ω' e n hn => ?_⟩
    by_cases hn' : n ∈ I'
    · exact g₂ ω ω' (fun m hm => e m (Finset.disjoint_right.1 hd hm)) n hn'
    · rw [g₁ ω n hn', g₁ ω' n hn', e n hn]

theorem w631199 {Y Y' : v973332 v642603} (k g : w328301) :
    w906595 (Y.move k.1) (Y'.move k.1) g ↔ w906595 Y Y' (k⁻¹ * g * k) := by
  constructor
  · rintro ⟨k₁, k₂⟩
    refine ⟨fun ω => ?_, fun ω ω' e => k₂ (k.1 ω) (k.1 ω') ?_⟩
    · have : Y (k.1.symm (g.1 (k.1 ω))) (k.1.symm (k.1 ω)) := k₁ (k.1 ω)
      rwa [Equiv.symm_apply_apply] at this
    · change Y' (k.1.symm (k.1 ω)) (k.1.symm (k.1 ω'))
      rwa [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  · rintro ⟨k₁, k₂⟩
    refine ⟨fun ω => ?_, fun ω ω' e => ?_⟩
    · have : Y (k.1.symm (g.1 (k.1 (k.1.symm ω)))) (k.1.symm ω) := k₁ (k.1.symm ω)
      rwa [Equiv.apply_symm_apply] at this
    · have : Y' (k.1.symm (g.1 (k.1 (k.1.symm ω)))) (k.1.symm (g.1 (k.1 (k.1.symm ω')))) := k₂ _ _ e
      rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this

theorem w959297 {σ g : w328301} {τ : ℕ → Equiv.Perm ℕ} (hσ : σ.1 = w266480 τ) {I' I'' : Finset v642603}
    (hI : ∀ n, n ∈ I'' ↔ w066047 τ n ∈ I') (hg : Renaming g.1 I') : Renaming (σ⁻¹ * g * σ).1 I'' := by
  obtain ⟨g₁, g₂⟩ := w674371.1 hg
  have val : ∀ ω n, (σ⁻¹ * g * σ).1 ω n = g.1 (w266480 τ ω) (w066047 τ n) := fun ω n => by
    change σ.1.symm (g.1 (σ.1 ω)) n = _
    rw [hσ]; rfl
  refine w674371.2 ⟨fun ω n hn => ?_, fun ω ω' e n hn => ?_⟩
  · rw [val, g₁ _ _ (mt (hI n).2 hn)]
    exact congrFun ((w266480 τ).symm_apply_apply ω) n
  · rw [val, val]
    refine g₂ _ _ (fun m hm => e (m.1, (τ m.1).symm m.2) ((hI _).2 ?_)) _ ((hI n).1 hn)
    have back : w066047 τ (m.1, (τ m.1).symm m.2) = m := Prod.ext rfl ((τ m.1).apply_symm_apply m.2)
    exact back.symm ▸ hm

theorem w497811 {σ g : w328301} {J J' : Finset v642603} (hσ : w617952 σ J J') {I' : Finset v642603} (hg : Renaming g.1 I') :
    ∃ I'', Renaming (σ⁻¹ * g * σ).1 I'' ∧ (Disjoint I' J' → Disjoint I'' J) ∧
      ∀ A, Disjoint A (J ∪ J') → Disjoint A I' → Disjoint A I'' := by
  obtain ⟨τ, hτ, inv, im, out⟩ := hσ
  have mem : ∀ n, n ∈ I'.image (w066047 τ) ↔ w066047 τ n ∈ I' := fun n => by
    rw [Finset.mem_image]
    exact ⟨fun ⟨m, hm, e⟩ => by rwa [← e, inv], fun h => ⟨_, h, inv n⟩⟩
  refine ⟨_, w959297 hτ mem hg, fun hd => ?_, fun A hA hd => ?_⟩
  · refine Finset.disjoint_left.2 fun n hn w513829 => Finset.disjoint_left.1 hd ((mem n).1 hn) ?_
    exact im ▸ Finset.mem_image_of_mem _ w513829
  · refine Finset.disjoint_left.2 fun n hn hn' => Finset.disjoint_left.1 hd hn ?_
    have w513829 := Finset.notMem_union.1 (Finset.disjoint_left.1 hA hn)
    exact out n w513829.1 w513829.2 ▸ (mem n).1 hn'

end w357961.w080701.w046331
