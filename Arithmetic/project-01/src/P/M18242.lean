import P.M20993
import P.M54276

open Filter Topology UniformSpace
open scoped InnerProductSpace
open w341306 w341306.w776185
namespace w675311.w776185

theorem w077193 : w580170 → w085210 → v190684 → w115054 → w990077 := by
  intro w224134 w282588 str w333840 S _ _ P hP r b ⟨hb, sp⟩
  obtain ⟨w488808, e, e', -, -, -, w005041, -, -, -, -, -, -, -, -, ad, -⟩ := w282588 S P hP.1
  obtain ⟨s1, s2⟩ := str S P hP
  have w415444 := w333840 S P hP
  have w396367 : v393366 P.d P.d' := fun u v => by
    rw [e', LinearMap.add_apply, inner_add_right, ← w488808.w002578 u v, ← w488808.adj u v, ← inner_add_left]
    exact congrArg (⟪·, v⟫_ℂ) (LinearMap.congr_fun e u)
  have w841755 : ∀ y ∈ P.v784864, ∀ i, y.completion (b i) ∈ Submodule.span ℂ (Set.range b) := fun y m i =>
    sp.ge (s2 y m _ (sp.le (Submodule.subset_span ⟨i, rfl⟩)))
  have mu := fun y (m : y ∈ P.v784864) => (ad y m).elim fun y' h => w399263.mul hb (y := y) (y' := y') h.2.symm (w841755 y m) (w841755 y' h.1) (w718061 b) fun _ => rfl
  have m1 : w718061 b 1 = 1 := Matrix.ext fun i j => (congrArg (⟪b i, ·⟫_ℂ) (w399263.w598863 (b j))).trans (orthonormal_iff_ite.1 hb i j)
  have w098071 : P.N ∈ P.v784864 := Algebra.subset_adjoin (Or.inl rfl)
  have w250711 : P.L ∈ P.v784864 := Algebra.subset_adjoin (Or.inr (Or.inl rfl))
  have w416511 : P.Λ ∈ P.v784864 := Algebra.subset_adjoin (Or.inr (Or.inr rfl))
  have w485854 := (w399263.v185148 (w718061 b) m1 (T := P.T) fun x => ((mu _ (add_mem w098071 (P.v784864.smul_mem (sub_mem w250711 w416511) _))).1 x).2).2
  have wt : ∀ X c, w654877 P.h X c → w654877 (w718061 b P.h) (w718061 b X) c := fun X c h => by
    unfold w654877 at h ⊢
    rw [← ((mu _ w005041).1 X).1, ← ((mu _ w005041).1 X).2, ← map_sub, h, map_smul]
  have st : ∀ k ∈ Submodule.span ℂ (Set.range b), ∃ s : ℕ → S, Tendsto (fun j => (s j : Completion S)) atTop (𝓝 k) ∧
      (Tendsto (fun j => P.v809484 (s j)) atTop (𝓝 0) ∧ Tendsto (fun j => P.w610938 (s j)) atTop (𝓝 0)) ∧
        Tendsto (fun j => P.w199037 (s j)) atTop (𝓝 0) ∧ Tendsto (fun j => P.w277698 (s j)) atTop (𝓝 0) := fun k m => by
    obtain ⟨s, h1, h2⟩ := (s1 k).1.1 (sp.le m)
    exact ⟨s, h1, ⟨h2 _ (by simp), h2 _ (by simp)⟩, h2 _ (by simp), h2 _ (by simp)⟩
  have w743629 : ∀ X ∈ [(P.d, P.d'), (P.v809484, P.w610938), (P.w199037, P.w277698)], ∀ a ∈ (Submodule.span ℂ (Set.range b))ᗮ, w189363.w280460 X.2 a →
      ∃ s : ℕ → S, Tendsto (fun j => ((X.1 (s j) : S) : Completion S)) atTop (𝓝 a) := fun X m a w845128 p => by
    obtain ⟨u, -, s, -, h⟩ := w415444 a (sp ▸ w845128) X m p
    exact ⟨s, h⟩
  refine ⟨?_, m1, mu, fun x x' h => Matrix.ext fun i j => (w399263.w252604 h (b i) (b j)).symm.trans (inner_conj_symm _ _).symm, ?_, ?_,
    ⟨?_, wt _ _ hP.1.sl.hL, wt _ _ hP.1.sl.hΛ, ?_⟩, fun u => ?_, fun x β => w399263.bound hb _ _ (w399263.w479734 x) β, ?_, fun s z t => ⟨w399263.w870350 w396367 ?_, w399263.w870350 w396367.symm z⟩⟩
  · rw [← sp, finrank_span_eq_card hb.linearIndependent, Fintype.card_fin]
  · exact (w485854 _).symm.trans ((congrArg (w718061 b) hP.1.w779923).trans (map_zero _))
  · exact (map_sum (w718061 b) _ _).trans (Finset.sum_congr rfl fun k _ => (map_smul _ _ _).trans (congrArg _ (w485854 _)))
  · rw [← ((mu _ w250711).1 _).1, ← ((mu _ w250711).1 _).2, ← map_sub, hP.1.sl.w921594]
  · obtain ⟨n, hn⟩ := hP.1.sl.nil
    exact ⟨n, by rw [← (w399263.v185148 (w718061 b) m1 fun x => ((mu _ w416511).1 x).2).1, hn, map_zero]⟩
  · rw [← sp]
    exact ⟨(w399263.size hb u).1, (w399263.size hb u).2, w399263.w739853 u⟩
  · refine List.forall_mem_cons.2 ⟨w399263.v395425 hb w396367 (fun k m => (st k m).imp fun s h => ⟨h.1, ?_, ?_⟩) (w743629 (P.d, P.d') (.head _)), List.forall_mem_cons.2
      ⟨w399263.v395425 hb w488808.w002578 (fun k m => (st k m).imp fun s h => ⟨h.1, h.2.1⟩) (w743629 (P.v809484, P.w610938) (.tail _ (.head _))), List.forall_mem_singleton.2
        (w399263.v395425 hb w488808.adj (fun k m => (st k m).imp fun s h => ⟨h.1, h.2.2⟩) (w743629 (P.w199037, P.w277698) (.tail _ (.tail _ (.head _)))))⟩⟩
    · have := h.2.1.1.add h.2.2.1
      rw [add_zero] at this
      exact this.congr fun j => (LinearMap.congr_fun e _).symm
    · have := h.2.1.2.add h.2.2.2
      rw [add_zero] at this
      exact this.congr fun j => (LinearMap.congr_fun e' _).symm
  · have : P.σ s = (-1 : ℂ) ^ 0 • s := ((w224134 _ P.n P.T).2.2.2 S w399263.w687699 0 s (Nat.zero_le _) (t.trans (by simp [v272779]))).2
    show -(P.σ (P.d (P.σ s))) = 0
    rw [this, map_smul, z, smul_zero, map_zero, neg_zero]

end w675311.w776185
