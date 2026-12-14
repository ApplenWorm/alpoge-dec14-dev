module

public import P.M05742
public import P.M44948
public import P.M80661
public import P.M25209
public import P.M39815

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w047857.w928486
open w357961 w357961.w080701 w357961.w560388 w903466 Matrix w920300.w296662

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] {n : ℕ} {ζ : w357961.w075803.w745122 W n} {ξ : w672285 W n}
  {κ : ℝ} {ι : Type} [Fintype ι] [DecidableEq ι]

section w895936

theorem w235487 {Γ : Type} {Z : w131897 → Γ} (w512847 : Loc Z) :
    ∃ (g : ℕ → w328301) (I : ℕ → Finset v642603), Pairwise (fun i j => Disjoint (I i) (I j)) ∧
      ∀ i, DependsOn (w205776 (g i) Z) (I i : Set v642603) := by
  choose f J w513829 w578199 using fun K : Finset v642603 => w063112.w413485 w512847 K
  let acc : ℕ → Finset v642603 := fun k => Nat.rec ∅ (fun _ A => A ∪ J A) k
  refine ⟨fun i => f (acc i), fun i => J (acc i), ?_, fun i => w578199 _⟩
  have hsub : ∀ i j, i < j → J (acc i) ⊆ acc j := by
    intro i j hij
    induction j with
    | zero => omega
    | succ j ih =>
      show J (acc i) ⊆ acc j ∪ J (acc j)
      rcases Nat.lt_succ_iff_lt_or_eq.mp hij with h | h
      · exact (ih h).trans Finset.subset_union_left
      · subst h
        exact Finset.subset_union_right
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact (w513829 (acc j)).mono_left (hsub i j h)
  · exact ((w513829 (acc i)).mono_left (hsub j i h)).symm

theorem w490008 {u v : ℕ → W.M.F} {N : ℕ} (h : ∀ k < N, u k = v k) :
    ∀ K ≤ N, w080701.w502595 u K = w080701.w502595 v K := by
  intro K hK
  induction K with
  | zero => rfl
  | succ K ih =>
    show w080701.w502595 u K ⊞₂ u K = w080701.w502595 v K ⊞₂ v K
    rw [ih (by omega), h K (by omega)]

end w895936

theorem v427434 {ρ : Type} [Fintype ρ] [DecidableEq ρ] (hξ : w970193 ζ ξ κ) {w : Matrix ι ι (v608917 p)}
    (hw : w012146 w) {M : Matrix ρ ρ (v608917 p)} (hM : w012146 M) (e : ι ↪ ρ) (L : Matrix ι ρ ℤ)
    (hML : M.submatrix e id = w * L.map (Int.cast : ℤ → v608917 p))
    (Z : ρ → w131897 → ZMod (p ^ n)) (w512847 : w369767 fun ω α => Z α ω) (Y : ι → w131897 → ZMod (p ^ n))
    (hY : ∀ α ω, ∑ β, (L α β : ZMod (p ^ n)) * Z β ω = Y α ω) (w388665 : w369767 fun ω α => Y α ω)
    (b : ρ × Fin n → ℝ≥0) (a : ι × Fin n → ℝ≥0) (w055743 : ∀ q, q.1 ∉ Set.range e → b q = 0)
    (hba : ∀ q, b (e q.1, q.2) = a q) :
    ξ Z M b = ξ Y w a := by
  have w189426 : w369767 fun ω α => ∑ β, (L α β : ZMod (p ^ n)) * Z β ω := by
    simp only [hY]
    exact w388665
  have w275348 := hξ.pull Z L w a w512847 w189426 hw
  have hY' : (fun α ω => ∑ β, (L α β : ZMod (p ^ n)) * Z β ω) = Y := funext fun α => funext fun ω => hY α ω
  rw [hY'] at w275348
  have hb : (fun q : ι × Fin n => b (e q.1, q.2)) = a := funext hba
  rw [hξ.sub Z M e b w512847 hM w055743, hML, hb, w275348]

theorem w419085 (hξ : w970193 ζ ξ κ) {w : Matrix ι ι (v608917 p)} (hw : IsUnit w.det) (a : ι × Fin n → ℝ≥0)
    {E : w131897 → ι → ZMod (p ^ n)} (hE : w369767 E) : w521195 (ξ (fun α ω => E ω α) w a) := by
  have w631577 : w012146 w := w920300.w296662.w565755.v249888.w413537.w008069 hw
  obtain ⟨g, I, hdisj, w578199⟩ := w235487 hE.1
  have w313408 : ∀ i, g i • ξ (fun α ω => E ω α) w a = ξ (fun α ω => w205776 (g i) E ω α) w a := fun i =>
    hξ.w163620 (fun α ω => E ω α) w a (g i) hE w631577
  refine w896056 g fun N => ?_
  let w725258 : Fin (N + 1) → w131897 → ι → ZMod (p ^ n) := fun i => w205776 (g i) E
  have w148147 : w369767 fun ω (i : Fin (N + 1)) => w725258 i ω :=
    w834876.2 ⟨fun i => w369767.w205776 hE _, w063112.w902886 (I := fun i : Fin (N + 1) => I i)
      (fun i => w578199 i) fun i j hij => hdisj (Fin.val_injective.ne hij)⟩
  let Y : ι × Fin (N + 1) → w131897 → ZMod (p ^ n) := fun q ω => w725258 q.2 ω q.1
  have hY : w369767 fun ω q => Y q ω :=
    w063112.w523873 w148147
      ⟨fun F q => F q.2 q.1, fun G i α => G (α, i), fun F => rfl, fun G => rfl⟩
  let w103826 : Matrix (ι × Fin (N + 1)) (ι × Fin (N + 1)) (v608917 p) := Matrix.blockDiagonal fun _ => w
  have w703229 : w012146 w103826 := w920300.w296662.w565755.v249888.w413537.w008069
    (by rw [Matrix.det_blockDiagonal, Finset.prod_const]; exact hw.pow _)
  let w601501 : ℕ → (ι × Fin (N + 1)) × Fin n → ℝ≥0 := fun k q => if (q.1.2 : ℕ) = k then a (q.1.1, q.2) else 0
  have w000881 : ∀ k (hk : k < N + 1), ξ Y w103826 (w601501 k) = g k • ξ (fun α ω => E ω α) w a := by
    intro k hk
    rw [w313408 k]
    set t : Fin (N + 1) := ⟨k, hk⟩
    refine v427434 hξ w631577 w703229 (Function.Embedding.sectL ι t)
      (Matrix.of fun α q => if q = (α, t) then 1 else 0) ?_ Y hY _ ?_ (w369767.w205776 hE (g k)) (w601501 k) a ?_
      fun q => if_pos rfl
    · refine Matrix.ext fun α q => ?_
      obtain ⟨β, j⟩ := q
      by_cases h : t = j
      · subst h
        simp [w103826, Matrix.blockDiagonal_apply, Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply]
      · simp [w103826, Matrix.blockDiagonal_apply, Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply, h, Ne.symm h]
    · intro α ω
      simp [Y, w725258, t, Matrix.of_apply]
    · rintro ⟨⟨β, j⟩, l⟩ h
      show (if (j : ℕ) = k then a (β, l) else 0) = 0
      rw [if_neg]
      intro hj
      exact h ⟨β, Prod.ext rfl (Fin.ext hj.symm)⟩
  have w579418 : ξ Y w103826 0 = 0 := by
    have h0 := hξ.smul Y w103826 0 0 hY w703229
    rw [zero_smul, w903466.zero_smul'] at h0
    exact h0
  have hsum : ∀ K, ξ Y w103826 (∑ k ∈ Finset.range K, w601501 k) = w080701.w502595 (fun k => ξ Y w103826 (w601501 k)) K := by
    intro K
    induction K with
    | zero => rw [Finset.sum_range_zero, w579418]; rfl
    | succ K ih =>
      rw [Finset.sum_range_succ, hξ.add Y w103826 _ _ hY w703229, ih]
      rfl
  have w118788 : w530770 (ξ Y w103826 (∑ k ∈ Finset.range N, w601501 k)) (ξ Y w103826 (w601501 N)) = 0 := by
    rw [hξ.gram Y w103826 _ _ hY w703229]
    refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun q' _ => ?_
    simp only [w075803.v376252]
    split_ifs with h
    · by_cases hN : (q'.1.2 : ℕ) = N
      · have h0 : (∑ k ∈ Finset.range N, w601501 k) q = 0 := by
          rw [Finset.sum_apply]
          refine Finset.sum_eq_zero fun k hk => ?_
          show (if (q.1.2 : ℕ) = k then a (q.1.1, q.2) else 0) = 0
          rw [if_neg]
          rw [h, hN]
          exact (Finset.mem_range.1 hk).ne'
        rw [h0]
        simp
      · have h0 : w601501 N q' = 0 := if_neg hN
        rw [h0]
        simp
    · simp
  have hL : w080701.w502595 (fun i => g i • ξ (fun α ω => E ω α) w a) N =
      ξ Y w103826 (∑ k ∈ Finset.range N, w601501 k) := by
    rw [hsum N]
    exact w490008 (N := N) (fun k hk => (w000881 k (by omega)).symm) N le_rfl
  rw [hL, ← w000881 N (Nat.lt_succ_self N)]
  exact w118788

end w920300.w047857.w928486
