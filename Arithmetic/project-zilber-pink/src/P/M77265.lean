import P.M34378

set_option autoImplicit false

noncomputable section
namespace w581521.N.A
open Module Submodule
variable {G : Type} [LieRing G] [LieAlgebra ℝ G]
variable [FiniteDimensional ℝ G] {κ : G →ₗ[ℝ] G →ₗ[ℝ] ℝ} {θ : G →ₗ[ℝ] G} {y : G} {p : ∀ r, (Fin r → G) → Prop} {r : ℕ}
  {e : Fin r → G} {W : ℤ → Submodule ℝ G}

omit [FiniteDimensional ℝ G] in
theorem w111766.w793330 (C : w111766 κ θ) (i : Fin r) : θ (v674267 e (θ ∘ e) i) = -v674267 e (θ ∘ e) i := by
  rw [v674267, map_smul, C.lie, Function.comp_apply, C.sq, ← lie_skew, smul_neg]

theorem Or.v099498 (C : w111766 κ θ) (O : Or θ y e) (wt : ∀ (m : Fin r → ℝ) (x : G), x ≠ 0 →
    (∀ i, ⁅v674267 e (θ ∘ e) i, x⁆ = m i • x) → ∑ i, |m i| ≤ 2 ∧ ∀ i, ∃ k : ℤ, m i = k) : w196953 e (θ ∘ e) :=
  ⟨O.w221971, fun i j => (C.lie _ _).symm.trans (by rw [O.w221971, map_zero]), O.w160708, O.he,
    fun i => C.w545496 (C.w793330 i) (O.he i), fun i => C.w471465 (C.w793330 i), wt⟩

omit [FiniteDimensional ℝ G] in
theorem Or.w562020 (O : Or θ y e) (s : Finset (Fin r)) (j : Fin r) :
    ⁅w196953.v460018 e (θ ∘ e) s, e j⁆ = (if j ∈ s then (2 : ℝ) else 0) • e j := by
  simpa using w196953.w498121 (fun i => O.v314753 i j) s

theorem Or.w881442 (P : w806778 κ θ y p) (O : Or θ y e) (F : w196953 e (θ ∘ e)) (s : Finset (Fin r)) :
    w279396 θ y (∑ i ∈ s, e i) (w196953.v460018 e (θ ∘ e) s) := by
  have n : θ (w196953.v460018 e (θ ∘ e) s) = -w196953.v460018 e (θ ∘ e) s := by simp [w196953.v460018, P.w793330]
  refine ⟨by simpa [-map_sum, w196953.v460018] using (O.v629579 s 1 1).symm, ?_, ?_, fun c x h k => F.w641148 h k⟩
  · rw [lie_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j h => by rw [O.w562020, if_pos h]
  · have : y - (∑ i ∈ s, e i + θ (∑ i ∈ s, e i)) = y - ∑ j, (e j + θ (e j)) + ∑ j ∈ sᶜ, (e j + θ (e j)) := by
      rw [← Finset.sum_add_sum_compl s, map_sum, Finset.sum_add_distrib (s := s)]
      abel
    rw [this, lie_add, w196953.w498121 (m := 0) (by simpa [-lie_sub] using O.v750528 P), lie_sum, Finset.sum_eq_zero (s := sᶜ)
      fun j h => by rw [lie_add, P.w545496 n (O.w562020 s j), O.w562020, if_neg (Finset.mem_compl.1 h)]; simp]
    simp

theorem w279396.w778835 {E w : G} (P : w806778 κ θ y p) (T : w279396 θ y E w) {a b c : G} (ha : a ∈ ev w 2) (hb : b ∈ ev w 2)
    (hc : c ∈ ev w 2) (x : G) : ⁅a, ⁅b, ⁅c, x⁆⁆⁆ = 0 :=
  w223388 (S := ⊤) (P := LinearMap.ker (ad a * ad b * ad c)) (P.w471465 (T.v480196 P)) (fun _ _ => trivial) (fun m x _ n h =>
    T.w641148 _ _ (lt_abs.2 (.inl (by linarith [(abs_le.1 (le_of_not_gt fun k => n (T.w641148 m x k h))).1])))
      (w225065 (w484307.1 ha) (w225065 (w484307.1 hb) (w225065 (w484307.1 hc) h)))) mem_top

theorem w196953.w803773 {f : Fin r → G} (F : w196953 e f) (s : Finset (Fin r)) {P : Submodule ℝ G}
    (h : ∀ (c : ℝ) (x : G), c * (c ^ 2 - 4) * (c ^ 2 - 1) = 0 → ⁅w196953.v460018 e f s, x⁆ = c • x → x ∈ P) : ⊤ ≤ P :=
  F.v777704 (fun _ _ _ => trivial) fun m x _ n b => h _ x (by
    rcases v022429 (F.wt m x n b).1 (F.wt m x n b).2 with z | ⟨a, b, σ, τ, s1, s2, -, w886459, -⟩
    · simp [z]
    · rw [w886459]
      rcases s1 with rfl | rfl <;> rcases s2 with rfl | rfl | rfl <;> split_ifs <;> norm_num) (w196953.w498121 b s)

theorem w280525 (C : w111766 κ θ) (F : w559729 W) (D : Dual κ W) {H : G} {ψ : ℤ → ℝ} (h : ∀ b, ∀ x ∈ w779923 W θ b, ⁅H, x⁆ = ψ b • x)
    (b : ℤ) : w397177 H (W b) := by
  obtain ⟨H', a1, a2, -⟩ := w297005 C F D
  refine fun _ m => w223388 (P := (W b).comap (ad H)) (F.w471465 a2) (F.w457624 (F.w579066 a2 (lie_self _)) b) (fun c x m n k => ?_) m
  obtain ⟨c, rfl, -⟩ := F.v957260 a2 n k
  exact (congrArg (· ∈ W b) (h c x (w134181 C F a2 a1 k))).mpr (smul_mem _ _ m)

theorem w451289 (P : w806778 κ θ y p) (F : w559729 W) (D : Dual κ W) (v : G) : ∃ s ∈ W 0, ⁅y, v - s⁆ = 0 := by
  have : ⊤ ≤ W 0 ⊔ LinearMap.ker (ad y) := (w572680 P.tow111766 F D).ge.trans (iSup_le fun b x h => by
    rcases le_total 0 b with k | k
    · exact mem_sup_left (F.anti k h.1)
    · exact mem_sup.2 ⟨-θ x, neg_mem (F.anti (neg_nonneg.2 k) h.2), x + θ x,
        P.w481399 _ (by rw [map_add, P.sq, add_comm]), by abel⟩)
  obtain ⟨s, a, t, b, rfl⟩ := mem_sup.1 (this (mem_top (x := v)))
  exact ⟨s, a, by rwa [add_sub_cancel_left]⟩

theorem rel (C : w111766 κ θ) {S : Submodule ℝ G} (st : ∀ x ∈ S, θ x ∈ S) : ∃ q : G →ₗ[ℝ] G, (∀ x, q x = 0 ↔ x ∈ S) ∧
    ∀ θ, w111766 κ θ → (∀ x ∈ S, θ x ∈ S) → ∀ x, q (θ x) = θ (q x) ∧ w553413 κ θ (q x) (q x) ≤ w553413 κ θ x x := by
  let T := ⨅ u ∈ S, LinearMap.ker (κ u)
  have w377402 : ∀ x, x ∈ T ↔ ∀ u ∈ S, κ u x = 0 := by simp [T]
  have h : IsCompl T S := ⟨disjoint_def.2 fun x a b => C.w562895 (by rw [w111766.w128473, ← C.iso, (w377402 x).1 a _ (st x b), neg_zero]),
    codisjoint_iff_le_sup.2 fun x _ => by
      obtain ⟨r, a, b⟩ := C.proj S x
      refine mem_sup.2 ⟨x - r, (w377402 _).2 fun u m => ?_, r, a, by abel⟩
      have := b _ (st u m)
      rwa [w111766.w128473, C.iso, C.sq, neg_eq_zero] at this⟩
  obtain ⟨q, w087246, w105579⟩ : ∃ q : G →ₗ[ℝ] G, (∀ x ∈ T, q x = x) ∧ ∀ x ∈ S, q x = 0 :=
    ⟨LinearMap.ofIsCompl h T.subtype 0, fun x a => LinearMap.ofIsCompl_apply_left h ⟨x, a⟩,
      fun x a => LinearMap.ofIsCompl_apply_right h ⟨x, a⟩⟩
  refine ⟨q, fun x => ⟨fun z => ?_, w105579 x⟩, fun θ C st x => ?_⟩ <;>
    obtain ⟨t, a, s, b, rfl⟩ := mem_sup.1 (h.sup_eq_top.ge (mem_top (x := x)))
  · rw [map_add, w087246 t a, w105579 s b, add_zero] at z
    rwa [z, zero_add]
  · have a' := (w377402 (θ t)).2 fun u m => by rw [← C.iso]; exact (w377402 t).1 a _ (st u m)
    have o : w553413 κ θ s t = 0 := neg_eq_zero.2 ((w377402 _).1 a' s b)
    simp [w087246 t a, w105579 s b, w087246 _ a', w105579 _ (st s b), C.w705123 t s, o, C.w374192]

theorem w095179 (C : w111766 κ θ) (F : w559729 W) (D : Dual κ W) (fix : θ y = y) {q : G →ₗ[ℝ] G} (w087246 : ∀ x, q (θ x) = θ (q x))
    (w105579 : ∀ b, ∀ x ∈ W b, q x ∈ W b) (w358612 : q y ∈ W 0) {ι : Type} {s : Finset ι} {b : ι → ℤ} {v : ι → G}
    (w573381 : ∀ i, v i ∈ w779923 W θ (b i)) (e : y = ∑ i ∈ s, v i) {i : ι} (m : i ∈ s) (n : b i ≠ 0)
    (u : ∀ j ∈ s, j ≠ i → b j ≠ b i) : q (v i) = 0 := by
  have g : ∀ i, q (v i) ∈ w779923 W θ (b i) := fun i => ⟨w105579 _ _ (w573381 i).1, mem_comap.2 (w087246 _ ▸ w105579 _ _ (w573381 i).2)⟩
  have k := w048244 C F D (g i) (c := 0) ⟨w358612, mem_comap.2 (by rwa [← w087246, fix])⟩ n.symm
  rw [e, map_sum, map_sum, Finset.sum_eq_single_of_mem i m fun j a c => w048244 C F D (g i) (g j) (u j a c)] at k
  exact C.w562895 k

end w581521.N.A
