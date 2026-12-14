import P.M86010

set_option autoImplicit false
noncomputable section
namespace w581521.w476154.X
open Matrix Filter Topology
variable {p : ℕ} [hp : Fact p.Prime] (S : w342987 p) {κ κ' w976281 : Type} {r : ℝ}
theorem w555023 [Fintype κ] [DecidableEq κ] {M : Matrix κ' κ ℚ_[p]} (h : w536022 r M) : w536022 r (S.up M) := fun i j => by
  simpa [w342987.up] using h i j
theorem w347699 [Fintype κ'] (M : Matrix w976281 κ' ℚ_[p]) (N : Matrix κ' κ ℚ_[p]) : S.up (M * N) = S.up M * S.up N := Matrix.map_mul
theorem v220620 [DecidableEq κ] : S.up (1 : Matrix κ κ ℚ_[p]) = 1 := Matrix.map_one _ (map_zero _) (map_one _)
theorem w548546 (M N : Matrix κ' κ ℚ_[p]) : S.up (M - N) = S.up M - S.up N := by ext i j; simp [w342987.up]
theorem w383175 (g : S.G) (M : Matrix κ' κ ℚ_[p]) : (S.up M).map (S.a g) = S.up M := by ext i j; simp [w342987.up]
theorem w487337 [Fintype κ'] (g : S.G) (M : Matrix w976281 κ' S.Λ) (N : Matrix κ' κ S.Λ) :
    (M * N).map (S.a g) = M.map (S.a g) * N.map (S.a g) := by ext i j; simp [Matrix.mul_apply]
theorem w973359 (g h : S.G) (M : Matrix κ' κ S.Λ) : (M.map (S.a h)).map (S.a g) = M.map (S.a (g * h)) := by ext i j; simp
theorem w309198 (M : Matrix κ' κ S.Λ) : M.map (S.a 1) = M := by ext i j; simp
theorem w664319 [DecidableEq κ] (g : S.G) : (1 : Matrix κ κ S.Λ).map (S.a g) = 1 := Matrix.map_one _ (map_zero _) (map_one _)
theorem w448358 (g : S.G) (M N : Matrix κ' κ S.Λ) : (M - N).map (S.a g) = M.map (S.a g) - N.map (S.a g) := by ext i j; simp
variable {S} {ζ : ℕ → S.Λ} {A : Subalgebra ℚ_[p] S.Λ} (T : S.w611102 ζ A)
include T
theorem w840775 (g : S.G) {M : Matrix κ' κ S.Λ} (h : w536022 r M) : w536022 r (M.map (S.a g)) := map _ (fun x => (T.iso g x).le) h
theorem w776523 {ι : Type} [Finite ι] (F : ι → Subgroup S.G) (hF : ∀ i, F i ∈ S.𝒪) {N : Subgroup S.G} (hN : N ∈ S.𝒪) :
    ∃ N' ∈ S.𝒪, N' ≤ N ∧ ∀ i, N' ≤ F i := by
  classical
  have := Fintype.ofFinite ι
  have : ∀ t : Finset ι, ∃ N' ∈ S.𝒪, N' ≤ N ∧ ∀ i ∈ t, N' ≤ F i := fun t => by
    induction t using Finset.induction_on with
    | empty => exact ⟨N, hN, le_rfl, by simp⟩
    | insert a t _ ih =>
      obtain ⟨N', h1, h2, h3⟩ := ih
      obtain ⟨N'', h4, h5⟩ := (T.w831843 N' h1).2.2.1 _ (hF a)
      refine ⟨N'', h4, (h5.trans inf_le_left).trans h2, fun i hi => ?_⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact h5.trans inf_le_right
      · exact (h5.trans inf_le_left).trans (h3 i hi)
  obtain ⟨N', a, b, c⟩ := this Finset.univ
  exact ⟨N', a, b, fun i => c i (Finset.mem_univ i)⟩
theorem v275329 [Finite κ] [Finite κ'] (M : Matrix κ' κ S.Λ) {ε : ℝ} (e : 0 < ε) {N : Subgroup S.G} (hN : N ∈ S.𝒪) :
    ∃ N' ∈ S.𝒪, N' ≤ N ∧ ∀ g ∈ N', w536022 ε (M.map (S.a g) - M) := by
  have : ∀ i : κ' × κ, ∃ N' ∈ S.𝒪, ∀ g ∈ N', ‖S.a g (M i.1 i.2) - M i.1 i.2‖ ≤ ε := fun i => by
    obtain ⟨y, hy, d⟩ := T.w942729.1.exists_dist_lt (M i.1 i.2) e
    obtain ⟨N', h1, h2⟩ := (T.w942729.2 y hy).2
    refine ⟨N', h1, fun g hg => ?_⟩
    rw [dist_eq_norm] at d
    have : S.a g (M i.1 i.2) - M i.1 i.2 = S.a g (M i.1 i.2 - y) + -(M i.1 i.2 - y) := by rw [map_sub, h2 g hg]; ring
    rw [this]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by rw [T.iso]; exact d.le) (by rw [norm_neg]; exact d.le))
  choose F h1 h2 using this
  obtain ⟨N', a, b, c⟩ := w776523 T F h1 hN
  exact ⟨N', a, b, fun g hg i j => h2 (i, j) g (c (i, j) hg)⟩
theorem v588094 [Fintype κ] [DecidableEq κ] {ρ : S.G → Matrix κ κ ℚ_[p]} (hc : S.w873598 ρ) {N : Subgroup S.G} (hN : N ∈ S.𝒪)
    (hm : S.w236054 N ρ) (h1 : ∀ g ∈ N, w536022 1 (ρ g)) (B : Matrix κ κ S.Λ) (hB : w536022 1 B) {δ ε : ℝ} (d0 : 0 ≤ δ) (e0 : 0 < ε)
    (h : ∀ g ∈ N ⊓ S.χ.ker, w536022 δ (S.up (ρ g) * B.map (S.a g) - B)) :
    ∃ B', w536022 (p * δ) (B' - B) ∧ ∀ g ∈ N ⊓ S.χ.ker, w536022 (p * ε) (S.up (ρ g) * B'.map (S.a g) - B') := by
  classical
  obtain ⟨w027302, ha, ha'⟩ := hc ε e0
  obtain ⟨w219439, hb, hb'⟩ := (T.w831843 N hN).2.2.1 w027302 ha
  obtain ⟨M, hM, hM1, hM2⟩ := v275329 T B e0 hb
  have w493005 : M ≤ N := hM1.trans (hb'.trans inf_le_left)
  let act : S.G → Matrix κ κ S.Λ → Matrix κ κ S.Λ := fun g X => S.up (ρ g) * X.map (S.a g)
  have am : ∀ g ∈ N, ∀ g' ∈ N, ∀ X, act (g * g') X = act g (act g' X) := fun g hg g' hg' X => by
    simp only [act, w487337, w383175, w973359, hm.2 g hg g' hg', w347699, Matrix.mul_assoc]
  have w942729 : ∀ g ∈ N, ∀ k ∈ M, w536022 ε (act g B - act (g * k) B) := fun g hg k hk => by
    have e : act g B - act (g * k) B = -(S.up (ρ g) * (S.up (ρ k - 1) * B.map (S.a k) + (B.map (S.a k) - B)).map (S.a g)) := by
      rw [am g hg k (w493005 hk), w548546, v220620, Matrix.sub_mul, Matrix.one_mul, sub_add_sub_cancel, w448358, Matrix.mul_sub, neg_sub]
    rw [e]
    exact v480196 (w073845 e0.le (w555023 S (h1 g hg)) (w840775 T g (add (w421980 e0.le
      (w555023 S (ha' k ((hM1.trans (hb'.trans inf_le_right)) hk))) (w840775 T k hB)) (hM2 k hk))))
  obtain ⟨n₀, x₀, y₀, α, hα, -, tr⟩ := T.bas M hM
  obtain ⟨-, fα, nα⟩ := hα α (Or.inl rfl)
  have := (T.w831843 N hN).1
  have w830720 := (T.w831843 M hM).1
  have := (T.w831843 M hM).2.1
  have := Fintype.ofFinite (S.χ.ker ⧸ M.subgroupOf S.χ.ker)
  rw [finsum_eq_sum_of_fintype] at tr
  have w460362 : ∀ x : S.G ⧸ N, ∃ s : S.G, (∃ h ∈ S.χ.ker, (h : S.G ⧸ N) = x) → s ∈ S.χ.ker ∧ (s : S.G ⧸ N) = x := fun x => by
    by_cases e : ∃ h ∈ S.χ.ker, (h : S.G ⧸ N) = x
    · obtain ⟨s, hs⟩ := e; exact ⟨s, fun _ => hs⟩
    · exact ⟨1, fun e' => (e e').elim⟩
  choose rep hr using w460362
  let n : S.G → S.G := fun h => h * (rep h)⁻¹
  have hn : ∀ h ∈ S.χ.ker, n h ∈ N ⊓ S.χ.ker := fun h hh => by
    obtain ⟨a, b⟩ := hr h ⟨h, hh, rfl⟩
    refine ⟨?_, S.χ.ker.mul_mem hh (S.χ.ker.inv_mem a)⟩
    refine (QuotientGroup.eq_one_iff (N := N) _).1 ?_
    simp [n, b]
  have w : ∀ g, ‖S.a g α‖ ≤ p := fun g => by rw [T.iso]; exact nα
  let F : (S.χ.ker ⧸ M.subgroupOf S.χ.ker) → Matrix κ κ S.Λ := fun c => S.a c.out.1 α • act (n c.out.1) B
  refine ⟨∑ c, F c, ?_, fun g hg => ?_⟩
  · have : ∑ c, F c - B = ∑ c : S.χ.ker ⧸ M.subgroupOf S.χ.ker, S.a c.out.1 α • (act (n c.out.1) B - B) := by
      simp only [F, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, tr, one_smul]
    rw [this]
    exact v078602 _ _ (by positivity) fun c _ => smul (w _) (h _ (hn _ c.out.2))
  · have e1 : S.up (ρ g) * (∑ c, F c).map (S.a g) = ∑ c : S.χ.ker ⧸ M.subgroupOf S.χ.ker,
        S.a (g * c.out.1) α • act (g * n c.out.1) B := by
      have : (∑ c, F c).map (S.a g) = ∑ c : S.χ.ker ⧸ M.subgroupOf S.χ.ker,
          S.a (g * c.out.1) α • (act (n c.out.1) B).map (S.a g) := by
        ext i j; simp [F, Matrix.sum_apply]
      rw [this, Matrix.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by rw [Matrix.mul_smul, am g hg.1 _ (hn _ c.out.2).1]
    rw [e1, ← Equiv.sum_comp (MulAction.toPerm (⟨g, hg.2⟩ : S.χ.ker)) F, ← Finset.sum_sub_distrib]
    refine v078602 _ _ (by positivity) fun c _ => ?_
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (M.subgroupOf S.χ.ker) ((⟨g, hg.2⟩ : S.χ.ker) * c.out)
    have w132921 : k.1.1 ∈ M := k.2
    have e2 : ((MulAction.toPerm (⟨g, hg.2⟩ : S.χ.ker) c).out : S.G) = g * c.out.1 * k.1.1 := by
      have : MulAction.toPerm (⟨g, hg.2⟩ : S.χ.ker) c = QuotientGroup.mk ((⟨g, hg.2⟩ : S.χ.ker) * c.out) := by
        conv_lhs => rw [← QuotientGroup.out_eq' c]
        rfl
      rw [this, hk]; rfl
    have w694113 : ((g * c.out.1 * k.1.1 : S.G) : S.G ⧸ N) = (c.out.1 : S.G) := by
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff g).2 hg.1,
        (QuotientGroup.eq_one_iff k.1.1).2 (w493005 w132921), one_mul, mul_one]
    have w033666 : n (g * c.out.1 * k.1.1) = g * n c.out.1 * (rep (c.out.1 : S.G) * k.1.1 * (rep (c.out.1 : S.G))⁻¹) := by
      simp only [n, w694113]; group
    have w574061 : S.a (g * c.out.1 * k.1.1) α = S.a (g * c.out.1) α := by
      rw [map_mul S.a (g * c.out.1), AlgEquiv.mul_apply, fα _ ⟨w132921, k.1.2⟩]
    simp only [F]
    rw [e2, w033666, w574061, ← smul_sub]
    exact smul (w _) (w942729 _ (N.mul_mem hg.1 (hn _ c.out.2).1) _ (w830720.conj_mem _ w132921 _))
omit T in
theorem v154339 : v998734 := by
  intro p _ S ζ A _ T κ _ _ ρ hc N hN r hm w575353 w460362 hr
  have p1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).pos
  have r1 : r ≤ 1 := by nlinarith
  have b : ∀ g ∈ N ⊓ S.χ.ker, w536022 r (S.up (ρ g) * (1 : Matrix κ κ S.Λ).map (S.a g) - 1) := fun g hg => by
    rw [w664319, Matrix.mul_one, ← v220620 S, ← w548546]; exact w555023 S (hr g hg.1)
  rcases w575353.eq_or_lt with rfl | w228715
  · exact ⟨1, by simpa using v665726 le_rfl, fun g hg => sub_eq_zero.1 (w999366 fun ε e => mono (b g hg) e.le)⟩
  let P : ℕ → Matrix κ κ S.Λ → Prop := fun n B => w536022 (r * p) (B - 1) ∧
    ∀ g ∈ N ⊓ S.χ.ker, w536022 (r * (1 / 2) ^ n) (S.up (ρ g) * B.map (S.a g) - B)
  have st : ∀ n B, P n B → ∃ B', P (n + 1) B' ∧ w536022 (p * r * (1 / 2) ^ n) (B' - B) := fun n B h => by
    obtain ⟨B', a, c⟩ := v588094 T hc hN hm (fun g hg => w305471 r1 (hr g hg)) B (w305471 w460362.le h.1) (ε := r * (1 / 2) ^ (n + 1) / p)
      (by positivity) (by positivity) h.2
    refine ⟨B', ⟨?_, fun g hg => mono (c g hg) (le_of_eq (by field_simp))⟩, by rwa [mul_assoc]⟩
    have := add (mono a (s := r * p) (by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right w575353 (pow_le_one₀ (by norm_num) (by norm_num)))
        (by positivity))) h.1
    rwa [sub_add_sub_cancel] at this
  choose! f hf hf' using st
  let B : ℕ → Matrix κ κ S.Λ := fun n => Nat.rec 1 f n
  have hB : ∀ n, P n (B n) := fun n => by
    induction n with
    | zero => exact ⟨by simpa [B] using v665726 (by positivity), fun g hg => by simpa [B] using b g hg⟩
    | succ n ih => exact hf n _ ih
  obtain ⟨L, t⟩ := v054060 B (by norm_num : (1 / 2 : ℝ) < 1) fun n => hf' n _ (hB n)
  refine ⟨L, w019138 (t.sub_const 1) tendsto_const_nhds (.of_forall fun n => (hB n).1), fun g hg => sub_eq_zero.1 ?_⟩
  have t' := ((w145740 (S.a g : S.Λ →+* S.Λ) (T.iso g) t).const_mul (S.up (ρ g))).sub t
  exact w999366 fun ε e => mono (w019138 t' (w281695 (by norm_num) (by norm_num)) (.of_forall fun n => (hB n).2 g hg)) e.le
end w581521.w476154.X
