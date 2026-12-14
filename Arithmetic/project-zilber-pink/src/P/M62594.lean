module
public import P.M92599
public import P.M90421
public import P.M88747
public import P.M50030
public import P.M25480
public import P.M68071

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.Cone
open w357961 w357961.w080701 w357961.w080701.w063112 w357961.w560388 w903466 v767560

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D)
  {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0} {E : w131897 → ZMod (p ^ n)}

variable {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0} {F : w131897 → σ → ZMod (p ^ n)}

omit [W.IsDense] in
theorem w783751 {Γ : Type} {Z : w131897 → Γ} {x y : W.M.F} (hx : v050344 Z x) (hy : v050344 Z y) : v050344 Z (x ⊞₂ y) := by
  intro g hg
  rw [w497732, hx g hg, hy g hg]

theorem w095176 {Γ : Type} [Fintype Γ] {Z : w131897 → Γ} (w512847 : w369767 Z) {ι : Type} (u : ι → W.M.F) (l : List ι)
    (hl : ∀ i ∈ l, v050344 Z (u i)) :
    v050344 Z ((l.map u).foldr (· ⊞₂ ·) 0) ∧
      w530770 (w851296 W Z) ((l.map u).foldr (· ⊞₂ ·) 0) = (l.map fun i => w530770 (w851296 W Z) (u i)).sum := by
  induction l with
  | nil => exact ⟨fun g _ => w834850 g, by simp⟩
  | cons i l ih =>
    have hi := hl i (List.mem_cons_self ..)
    obtain ⟨h₁, h₂⟩ := ih fun j hj => hl j (List.mem_cons_of_mem _ hj)
    refine ⟨w783751 hi h₁, ?_⟩
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    rw [w326123 w512847 hi h₁, h₂]

theorem w135128 (hA : ∀ α, w849085 n (A α)) (hF : w369767 F) (B : w036615) :
    -(∑ α, v296260 p n (A α)) ≤ w530770 (v896483 S n A F) (B.v480196 W) := by
  classical
  have w569623 : ∀ α, w369767 fun ω => F ω α := fun α => ((w834876 (E := fun α ω => F ω α)).1 hF).1 α
  obtain ⟨K, hK⟩ := hF.1.w205776 B.g⁻¹
  have hd : Disjoint B.I (K \ B.I) := Finset.disjoint_sdiff
  have hsplit := w352282.w765380 B.g hd
  have hneg : B.v480196 W = (⟨B.g, K \ B.I⟩ : w036615).top W ⊞₂ (⟨B.g, B.I ∪ (K \ B.I)⟩ : w036615).v480196 W :=
    (hsplit.w076362 (W := W)).2.2
  have step₁ : w530770 (v896483 S n A F) ((⟨B.g, K \ B.I⟩ : w036615).top W) +
      w530770 (v896483 S n A F) ((⟨B.g, B.I ∪ (K \ B.I)⟩ : w036615).v480196 W) ≤ w530770 (v896483 S n A F) (B.v480196 W) := by
    rw [hneg]
    exact w828581 _ _ _
  have hloc : Loc (w205776 B.g (w886509 (K \ B.I))) := (w977788 _).w205776 B.g
  have w243587 : w406324 ((⟨B.g, K \ B.I⟩ : w036615).top W) := by
    rw [w036615.v385934, w700113 B.g (w977788 _)]
    exact (w866599 hloc).w982659 hloc
  have step₂ : 0 ≤ w530770 (v896483 S n A F) ((⟨B.g, K \ B.I⟩ : w036615).top W) := by
    rw [w044525]
    refine le_trans ?_ (w667358 _ Finset.univ _)
    refine Finset.sum_nonneg fun α _ => ?_
    rw [w044525]
    exact w086207 S (hA α) (w569623 α) w243587
  have hIs : (⟨B.g, B.I ∪ (K \ B.I)⟩ : w036615).Is (w205776 B.g (w886509 (B.I ∪ (K \ B.I)))) := by
    have h₀ : (w036615.v114596 (B.I ∪ (K \ B.I))).Is (w886509 (B.I ∪ (K \ B.I))) :=
      w063112.w420725.2 (w787874 _)
    simpa [w036615.move, w036615.v114596] using w063112.w745077 h₀ B.g
  have hKL : K ⊆ B.I ∪ (K \ B.I) := fun k hk => by
    by_cases h : k ∈ B.I
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hk, h⟩)
  have key : ∀ ν ν' : w131897, w886509 (B.I ∪ (K \ B.I)) ν = w886509 (B.I ∪ (K \ B.I)) ν' →
      w205776 B.g⁻¹ F ν = w205776 B.g⁻¹ F ν' := by
    intro ν ν' hν
    have w350047 : w886509 K ν = w886509 K ν' := funext fun k => congrFun hν ⟨k.1, hKL k.2⟩
    rw [← w977548 hK ν, ← w977548 hK ν', w350047]
  have w887846 : w704569 F (w205776 B.g (w886509 (B.I ∪ (K \ B.I)))) := by
    intro ω ω' hω
    calc F ω = w205776 B.g (w205776 B.g⁻¹ F) ω := by rw [w099624]
      _ = w205776 B.g⁻¹ F (B.g.1.symm ω) := rfl
      _ = w205776 B.g⁻¹ F (B.g.1.symm ω') := key _    _ hω
      _ = w205776 B.g (w205776 B.g⁻¹ F) ω' := rfl
      _ = F ω' := by rw [w099624]
  have w408410 : (⟨B.g, B.I ∪ (K \ B.I)⟩ : w036615).w662836 (v896483 S n A F) :=
    ((w320221 S hA hF).mono w887846).on hIs.ge
  have w440857 : w530770 (v896483 S n A F) ((⟨B.g, B.I ∪ (K \ B.I)⟩ : w036615).top W) +
      w530770 (v896483 S n A F) ((⟨B.g, B.I ∪ (K \ B.I)⟩ : w036615).v480196 W) = 0 :=
    ((w036615.w224517 (W := W) _).w584887 _).1 (w036615.w626181 w408410)
  have w051239 : w369767 (w205776 B.g (w886509 (B.I ∪ (K \ B.I)))) := (w824000 _).w205776 B.g
  have w721131 : ∀ α, w704569 (fun ω => F ω α) (w205776 B.g (w886509 (B.I ∪ (K \ B.I)))) :=
    fun α ω ω' h => congrFun (w887846 ω ω' h) α
  have w749115 : ∀ α, w530770 (w851296 W (w205776 B.g (w886509 (B.I ∪ (K \ B.I))))) (w255659 S n (A α) fun ω => F ω α) =
      v296260 p n (A α) := by
    intro α
    obtain ⟨m, Y, hind, h₁, h₂⟩ := w154760 w051239 (w569623 α) (w721131 α)
    rw [w715882 h₂ h₁]
    exact w186632 S (hA α) (w569623 α) hind
  have w783908 : w530770 (v896483 S n A F) ((⟨B.g, B.I ∪ (K \ B.I)⟩ : w036615).top W) = ∑ α, v296260 p n (A α) := by
    rw [hIs.top, w044525]
    have hfix : ∀ α ∈ (Finset.univ : Finset σ).toList, v050344 (w205776 B.g (w886509 (B.I ∪ (K \ B.I))))
        (w255659 S n (A α) fun ω => F ω α) :=
      fun α _ => ((w005909 S (hA α)).eqv.v062926 (w569623 α)).mono (w721131 α)
    have h := (w095176 w051239 (fun α => w255659 S n (A α) fun ω => F ω α) _ hfix).2
    show w530770 _ (w381257 Finset.univ fun α => w255659 S n (A α) fun ω => F ω α) = _
    rw [w381257, h, Finset.sum_map_toList]
    exact Finset.sum_congr rfl fun α _ => w749115 α
  linarith

end w883580.Cone
