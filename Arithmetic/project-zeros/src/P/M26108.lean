module

public import P.M98568
@[expose] public section
noncomputable section
namespace w357961.w080701.w046331
variable {Γ Δ : Type}
theorem w947243 {I : Finset v642603} {ω ω' : w131897} : w253013 I ω ω' ↔ ∀ n ∈ I, ω n = ω' n := by
  rw [w253013, Setoid.ker_def, funext_iff, Subtype.forall]
theorem w741378 {I : Finset v642603} {ω ω' : w131897} : v187697 I ω ω' ↔ ∀ n ∉ I, ω n = ω' n := by
  rw [v187697, Setoid.ker_def, funext_iff, Subtype.forall]
theorem w674371 {g : Equiv.Perm w131897} {I : Finset v642603} : Renaming g I ↔
    (∀ ω, ∀ n ∉ I, g ω n = ω n) ∧ ∀ ω ω', (∀ n ∈ I, ω n = ω' n) → ∀ n ∈ I, g ω n = g ω' n := by
  simp only [Renaming, w741378, w947243]
theorem w514767 (g h : w328301) (Z : w131897 → Γ) : w205776 (g * h) Z = w205776 g (w205776 h Z) := rfl
theorem w708128 (Z : w131897 → Γ) : w205776 1 Z = Z := rfl
theorem w455801 (g : w328301) (Z : w131897 → Γ) : w205776 g⁻¹ (w205776 g Z) = Z :=
  funext fun _ => by simp [w205776, Equiv.Perm.inv_def]
theorem w570000 (g : w328301) (Z : w131897 → Γ) (Z' : w131897 → Δ) :
    w205776 g (v908891 Z Z') = v908891 (w205776 g Z) (w205776 g Z') := rfl
theorem w948667 {Z : w131897 → Γ} {Z' : w131897 → Δ} (w512847 : w704569 Z Z') {g : w328301}
    (hg : w205776 g Z' = Z') : w205776 g Z = Z := funext fun _ => w512847 _ _ (congrFun hg _)
theorem w945478 {Z : w131897 → Γ} {I : Finset v642603} (w512847 : DependsOn Z (I : Set v642603)) :
    w704569 Z (w886509 I) := fun _ _ hω => w512847 fun n hn => congrFun hω ⟨n, hn⟩
theorem w866709 (I : Finset v642603) : DependsOn (w886509 I) (I : Set v642603) :=
  fun _ _ h => funext fun n => h n n.2
theorem w601567 {Z : w131897 → Γ} {Z' : w131897 → Δ} (w512847 : w704569 Z Z') {I : Set v642603}
    (h : DependsOn Z' I) : DependsOn Z I := fun _ _ hω => w512847 _ _ (h hω)
theorem w020749 {Z : w131897 → Γ} {Z' : w131897 → Δ} {I I' : Finset v642603}
    (h : DependsOn Z (I : Set v642603)) (h' : DependsOn Z' (I' : Set v642603)) :
    DependsOn (v908891 Z Z') ((I ∪ I' : Finset v642603) : Set v642603) :=
  fun _ _ hω => Prod.ext (h fun n hn => hω n (by simp [hn])) (h' fun n hn => hω n (by simp [hn]))
theorem w771767 {g h : w328301} {I I' : Finset v642603} (hg : Renaming g.1 I)
    (hh : Renaming h.1 I') (hd : Disjoint I I') : g * h = h * g := by
  rw [w674371] at hg hh
  refine Subtype.ext (Equiv.ext fun ω => funext fun n => ?_)
  simp only [Subgroup.coe_mul, Equiv.Perm.mul_apply]
  by_cases hn : n ∈ I
  · rw [hh.1 _ n (Finset.disjoint_left.1 hd hn)]
    exact hg.2 _ _ (fun m hm => hh.1 ω m (Finset.disjoint_left.1 hd hm)) n hn
  by_cases hn' : n ∈ I'
  · rw [hg.1 _ n hn]
    exact hh.2 _ _ (fun m hm => (hg.1 ω m (Finset.disjoint_right.1 hd hm)).symm) n hn'
  rw [hg.1 _ n hn, hh.1 _ n hn', hh.1 _ n hn', hg.1 _ n hn]
def w906595 (Y Y' : v973332 v642603) (g : w328301) : Prop :=
  (∀ ω, Y (g.1 ω) ω) ∧ ∀ ω ω', Y' ω ω' → Y' (g.1 ω) (g.1 ω')
theorem w761394 {I : Finset v642603} {g : w328301} :
    w906595 (w253013 I) (v187697 I) g ↔ ∃ I', Renaming g.1 I' ∧ Disjoint I I' := by
  simp only [w906595, w947243, w741378]
  refine ⟨fun ⟨hfix, hoff⟩ => ?_, fun ⟨I', hg, hI⟩ => ?_⟩
  · obtain ⟨J, w513829⟩ := g.2; rw [w674371] at w513829
    refine ⟨J \ I, w674371.2 ⟨fun ω n hn => ?_, fun ω ω' h n hn => ?_⟩, Finset.disjoint_sdiff⟩
    · by_cases hnI : n ∈ I
      exacts [hfix ω n hnI, w513829.1 ω n fun w273250 => hn (Finset.mem_sdiff.2 ⟨w273250, hnI⟩)]
    obtain ⟨w273250, hnI⟩ := Finset.mem_sdiff.1 hn
    let ν : w131897 := fun m => if m ∈ I then ω m else ω' m
    rw [← w513829.2 ν ω (fun m hm => ?_) n w273250]
    · exact hoff ν ω' (fun m hm => by simp [ν, hm]) n hnI
    simp only [ν]; split_ifs with w438260
    exacts [rfl, (h m (Finset.mem_sdiff.2 ⟨hm, w438260⟩)).symm]
  rw [w674371] at hg
  refine ⟨fun ω n hn => hg.1 ω n (Finset.disjoint_left.1 hI hn), fun ω ω' h n hn => ?_⟩
  by_cases hn' : n ∈ I'
  · exact hg.2 ω ω' (fun m hm => h m (Finset.disjoint_right.1 hI hm)) n hn'
  simpa [hg.1 ω n hn', hg.1 ω' n hn'] using h n hn
private theorem w047161 {Y : v973332 v642603} {k : Equiv.Perm w131897} {a b : w131897} :
    Y.move k a b ↔ Y (k.symm a) (k.symm b) := Iff.rfl
theorem w631199 {Y Y' : v973332 v642603} (k g : w328301) :
    w906595 (Y.move k.1) (Y'.move k.1) g ↔ w906595 Y Y' (k⁻¹ * g * k) := by
  simp only [w906595, w047161, Subgroup.coe_mul, Subgroup.coe_inv, Equiv.Perm.mul_apply]
  exact ⟨fun ⟨h1, h2⟩ => ⟨fun ω => by simpa using h1 (k.1 ω), fun ω ω' h => by
      simpa using h2 (k.1 ω) (k.1 ω') (by simpa using h)⟩,
    fun ⟨h1, h2⟩ => ⟨fun ω => by simpa using h1 (k.1⁻¹ ω), fun ω ω' h => by simpa using h2 _ _ h⟩⟩
theorem w959297 {σ g : w328301} {τ : ℕ → Equiv.Perm ℕ} (hσ : σ.1 = w266480 τ) {I' I'' : Finset v642603}
    (hI : ∀ n, n ∈ I'' ↔ w066047 τ n ∈ I') (hg : Renaming g.1 I') :
    Renaming (σ⁻¹ * g * σ).1 I'' := by
  rw [w674371] at hg ⊢
  have hc : ∀ (ω : w131897) n, (σ⁻¹ * g * σ).1 ω n = g.1 (w266480 τ ω) (w066047 τ n) := fun ω n => by
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, Equiv.Perm.mul_apply, hσ]; rfl
  have hb : ∀ (ω : w131897) n, w266480 τ ω (w066047 τ n) = ω n := fun ω n =>
    show ω (n.1, (τ n.1).symm (τ n.1 n.2)) = ω n by rw [Equiv.symm_apply_apply]; rfl
  refine ⟨fun ω n hn => by rw [hc, hg.1 _ _ fun h' => hn ((hI n).2 h'), hb], fun ω ω' h n hn => ?_⟩
  rw [hc, hc]; refine hg.2 _ _ (fun m hm => ?_) _ ((hI n).1 hn)
  obtain ⟨m₀, rfl⟩ : ∃ m₀, w066047 τ m₀ = m :=
    ⟨(m.1, (τ m.1).symm m.2), Prod.ext rfl (Equiv.apply_symm_apply _ _)⟩
  rw [hb, hb]; exact h m₀ ((hI m₀).2 hm)
theorem w497811 {σ g : w328301} {J J' : Finset v642603} (hσ : w617952 σ J J') {I' : Finset v642603}
    (hg : Renaming g.1 I') :
    ∃ I'', Renaming (σ⁻¹ * g * σ).1 I'' ∧ (Disjoint I' J' → Disjoint I'' J) ∧
      ∀ A, Disjoint A (J ∪ J') → Disjoint A I' → Disjoint A I'' := by
  obtain ⟨τ, hστ, hinv, w513829, hfix⟩ := hσ
  have hI : ∀ n, n ∈ I'.image (w066047 τ) ↔ w066047 τ n ∈ I' := fun n =>
    ⟨fun hn => by obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hn; rwa [hinv],
      fun hn => Finset.mem_image.2 ⟨_, hn, hinv n⟩⟩
  refine ⟨_, w959297 hστ hI hg, fun hd => Finset.disjoint_left.2 fun n hn w273250 =>
      Finset.disjoint_left.1 hd ((hI n).1 hn) (w513829 ▸ Finset.mem_image_of_mem _ w273250),
    fun A hA hAI => Finset.disjoint_left.2 fun n hnA hn => ?_⟩
  obtain ⟨h1, h2⟩ := Finset.notMem_union.1 (Finset.disjoint_left.1 hA hnA)
  exact Finset.disjoint_left.1 hAI hnA (by simpa [hfix n h1 h2] using (hI n).1 hn)
end w357961.w080701.w046331
