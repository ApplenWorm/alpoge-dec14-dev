module
public import P.M46225
public import P.M18542

@[expose] public section

open scoped BigOperators NNReal
noncomputable section
namespace w357961.w904492
namespace w776451
open v747052.Sub w322504 w903466
variable {K : Type} [Field K] {M : w322504.{0} K} (c : v174840 M)

def w828377 (m : ℤ) : M.Sub Unit := c.z.step m ⊓ c.z'.step (-m)

structure v547096 (m : ℤ) (π : Module.End K M.W) : Prop where
  mem : ∀ w, (fun _ => π w) ∈ (w828377 c m).1
  fix : ∀ w, (fun _ => w) ∈ (w828377 c m).1 → π w = w
  sub : ∀ w, (fun _ => w) ∈ (c.z.step m).1 → (fun _ => w - π w) ∈ (c.z.step (m + 1)).1
  zero : ∀ w, (fun _ => w) ∈ (c.z.step (m + 1)).1 → π w = 0
  keep : ∀ S : M.Sub Unit, w560912.w911999 c.z c.z' S → ∀ w, (fun _ => w) ∈ S.1 → (fun _ => π w) ∈ S.1

private theorem w217454 (m : ℤ) (w : M.W) :
    (c.v420153.choose m).1 ((c.v420153.choose m).1 w) = (c.v420153.choose m).1 w :=
  LinearMap.congr_fun (congrArg Subtype.val (c.v420153.choose_spec.1 m)) w

private theorem w883577 (w : M.W) : ∑ l ∈ Finset.Icc (-(c.R : ℤ)) c.R, (c.v420153.choose l).1 w = w := by
  simpa using LinearMap.congr_fun (congrArg Subtype.val c.v420153.choose_spec.2.2.1) w

private theorem w265309 {l m : ℤ} (h : l ≠ m) (w : M.W) :
    (c.v420153.choose l).1 ((c.v420153.choose m).1 w) = 0 :=
  LinearMap.congr_fun (congrArg Subtype.val (c.v420153.choose_spec.2.1 l m h)) w

private theorem w428358 {P : ℤ → Prop} {l : ℤ} (hl : ¬ P l) {w : M.W} (h : (fun _ => w) ∈
    (⨆ i, ⨆ (_ : P i), v747052.Sub.v945542 (c.v420153.choose i) (⊤ : M.Sub Unit)).1) :
    (c.v420153.choose l).1 w = 0 := by
  have hle : (⨆ i, ⨆ (_ : P i), v747052.Sub.v945542 (c.v420153.choose i) (⊤ : M.Sub Unit)) ≤
      v747052.Sub.w884235 (c.v420153.choose l) ⊥ := iSup₂_le fun i hi => (v747052.Sub.w702029 _).le_iff_le.1 (by
    rw [← v747052.Sub.w135733, c.v420153.choose_spec.2.1 l i (fun e => hl (e ▸ hi)), v747052.Sub.w661116])
  exact congrFun (v747052.Sub.v860310.1 (v747052.Sub.w100211.1 (hle h))) ()

private theorem w371529 (m : ℤ) (w : M.W) :
    (fun _ => w) ∈ (c.z.step m).1 ↔ ∀ l < m, (c.v420153.choose l).1 w = 0 := by
  rw [c.v420153.choose_spec.2.2.2.2.1 m]
  refine ⟨fun h l hl => w428358 c (P := fun i => i ≥ m) (not_le.2 hl) h, fun h => ?_⟩
  rw [show (fun _ : Unit => w) = ∑ l ∈ Finset.Icc (-(c.R : ℤ)) c.R, fun _ => (c.v420153.choose l).1 w by
    funext; simp [Finset.sum_apply, w883577]]
  refine Submodule.sum_mem _ fun l _ => ?_
  by_cases hl : l < m
  · simp only [h l hl]; exact Submodule.zero_mem _
  · exact (le_iSup₂ (f := fun i (_ : i ≥ m) => v747052.Sub.v945542 (c.v420153.choose i) (⊤ : M.Sub Unit)) l
      (not_lt.1 hl)) ⟨fun _ => w, trivial, rfl⟩

private theorem w267828 (m : ℤ) (w : M.W) :
    (fun _ => w) ∈ (c.z.step ((m : ℝ) + 1)).1 ↔ ∀ l ≤ m, (c.v420153.choose l).1 w = 0 := by
  simpa only [Int.cast_add, Int.cast_one, Int.lt_add_one_iff] using w371529 c (m + 1) w

private theorem w473116 {m : ℤ} {w : M.W} (h : (fun _ => w) ∈ (c.z'.step (-m)).1) {l : ℤ} (hl : m < l) :
    (c.v420153.choose l).1 w = 0 :=
  w428358 c (P := fun i => i ≤ m) (not_le.2 hl) (c.v420153.choose_spec.2.2.2.2.2.1 m ▸ h)

private theorem w134548 (m : ℤ) : w828377 c m = v747052.Sub.v945542 (c.v420153.choose m) ⊤ :=
  (c.v420153.choose_spec.2.2.2.1 m).symm

theorem w615601 (m : ℤ) : ∃ π, v547096 c m π := by
  refine ⟨(c.v420153.choose m).1, fun w => w134548 c m ▸ ⟨fun _ => w, trivial, rfl⟩, fun w hw => ?_,
    fun w hw => (w267828 c m _).2 fun l hl => ?_, fun w hw => (w267828 c m w).1 hw m le_rfl,
    fun S hS w hw => (c.v420153.choose_spec.2.2.2.2.2.2 S).1 hS m ⟨_, hw, rfl⟩⟩
  · obtain ⟨v, -, w573381⟩ := (w134548 c m ▸ hw : (fun _ => w) ∈ (v747052.Sub.v945542 _ ⊤).1)
    rw [← congrFun w573381 ()]
    exact w217454 c m (v ())
  · rcases hl.lt_or_eq with hl | rfl
    · rw [map_sub, (w371529 c m w).1 hw l hl, w265309 c hl.ne, sub_zero]
    · rw [map_sub, w217454, sub_self]

theorem w860443 (m : ℤ) : c.z.step (m + 1) ⊓ w828377 c m = ⊥ := by
  refine eq_bot_iff.2 fun v w573381 => (Submodule.mem_bot K).2 (funext fun u => ?_)
  obtain ⟨h₁, -, h₂⟩ := w573381
  rw [show v = fun _ => v u from funext fun _ => rfl] at h₁ h₂
  rw [← w883577 c (v u)]
  exact Finset.sum_eq_zero fun l _ => (le_or_gt l m).elim ((w267828 c m _).1 h₁ l) (w473116 c h₂)

theorem w373909 {m : ℤ} (h : m < -c.R) : w828377 c m = ⊥ := by
  have h0 : c.v420153.choose m = 0 := by
    calc c.v420153.choose m = c.v420153.choose m * ∑ l ∈ Finset.Icc (-(c.R : ℤ)) c.R,
        c.v420153.choose l := by rw [c.v420153.choose_spec.2.2.1, mul_one]
      _ = 0 := by
        rw [Finset.mul_sum]
        exact Finset.sum_eq_zero fun l hl =>
          c.v420153.choose_spec.2.1 m l (by have := (Finset.mem_Icc.1 hl).1; omega)
  rw [w134548, h0, v747052.Sub.w661116]

theorem w969015 {T : M.Sub Unit} {Y : ℕ → M.Sub Unit} (N : ℕ) (hT : ∀ i < N, Y i ≤ T)
    (hY : ∀ i, Y i ≤ w828377 c (c.R - i)) : ∑ i ∈ Finset.range N, w553964 (Y i) ≤ w553964 T := by
  have w523915 : ∀ n i, i < n → Y i ≤ c.z.step ((c.R - n : ℤ) + 1) := fun n i hi =>
    (hY i).trans (inf_le_left.trans (c.z.anti (by
      push_cast; linarith [(by exact_mod_cast hi : (i : ℝ) + 1 ≤ n)])))
  have hsum : ∀ n, w553964 ((Finset.range n).sup Y) = ∑ i ∈ Finset.range n, w553964 (Y i) := by
    intro n
    induction n with
    | zero => simp [w629957]
    | succ n ih =>
      have hd : Y n ⊓ (Finset.range n).sup Y = ⊥ := by
        refine eq_bot_iff.2 ((inf_le_inf (hY n) (Finset.sup_le fun i hi =>
          w523915 n i (Finset.mem_range.1 hi))).trans ?_)
        rw [inf_comm]
        exact (w860443 c (c.R - n)).le
      have h := w863387 (Y n) ((Finset.range n).sup Y)
      rw [hd, w629957] at h
      rw [Finset.sum_range_succ, Finset.range_add_one, Finset.sup_insert, ← ih]; linarith
  rw [← hsum]
  exact w168669 (Finset.sup_le fun i hi => hT i (Finset.mem_range.1 hi))

theorem w608974 {x : M.F} {R q : ℕ} (hx : w327685 x R) (hq : q ≠ 0) (m a : ℤ) :
    w828377 c m ⊓ x.step a ≤ (x ⊞₂ (q : ℝ≥0) • c.z').step (a - q * m : ℤ) := by
  have hq' : ((q : ℝ≥0)) ≠ 0 := by exact_mod_cast hq
  rw [w327685.w823686 hx (c.w318804.smul q)]
  refine le_trans ?_ (le_iSup _ a)
  refine le_inf inf_le_right (inf_le_left.trans (inf_le_right.trans (le_of_eq ?_)))
  rw [w560912.w927538 hq']
  congr 1; push_cast; field_simp; ring

theorem w581434 {q e : ℕ} (x : Fin e → M.W) (i : Fin q) :
    v089970 M.W (trunc K q e) x i = if h : (i : ℕ) < e then x ⟨i, h⟩ else 0 := by
  rw [w830422]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨i, h⟩ (fun j _ hj => ?_) (by simp)]
    · simp [trunc]
    · simp [trunc, show (i : ℕ) ≠ j from fun e => hj (Fin.ext e.symm)]
  · exact Finset.sum_eq_zero fun j _ => by simp [trunc, show (i : ℕ) ≠ j by omega]

theorem v547096.w600011 {𝔟 : w657597 M} {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {e : ℕ} {κ : Fin e → M.W}
    (hκ : v089970 M.W (w741098 g e) κ ∈ (𝔟.b e).1) {i : Fin e}
    (h : ∀ i' : Fin e, (fun _ => κ i') ∈ (c.z.step (c.R - i' + if (i' : ℕ) < i then 1 else 0)).1)
    {π} (hπ : v547096 c (c.R - i) π) : (fun _ => π (κ i)) ∈ (𝔟.w467236 g c).1 := by
  by_cases hi : (i : ℕ) ≤ 2 * c.R
  · have hc : (((c.R : ℤ) - (i : ℕ) : ℤ) : ℝ) = (c.R : ℝ) - (i : ℕ) := by push_cast; ring
    have w227262 : (fun _ => κ i) ∈ (c.z.step (((c.R : ℤ) - (i : ℕ) : ℤ) : ℝ)).1 := by
      rw [hc]; simpa using h i
    have hlead : (fun _ => κ i) ∈ ((𝔟.w324956 g (2 * c.R + 1) ⊓ w264436 fun i' : Fin (2 * c.R + 1) =>
        c.z.step (c.R - i' + if (i' : ℕ) < (i : ℕ) then 1 else 0)).map (v724479 K _ i)).1 := by
      refine ⟨v089970 M.W (trunc K (2 * c.R + 1) e) κ, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
      · exact (le_iSup (fun e' => ((𝔟.b e').v663963 (w741098 g e')).map (trunc K (2 * c.R + 1) e')) e)
          ⟨κ, hκ, rfl⟩
      · refine (w380618 _ _).2 fun i' => ?_
        rw [w581434]
        by_cases h' : (i' : ℕ) < e <;> simp only [h', ↓reduceDIte]
        exacts [h ⟨i', h'⟩, Submodule.zero_mem _]
      · funext u
        rw [w830422, Finset.sum_eq_single ⟨i, by omega⟩ (fun j _ hj => ?_) (by simp)]
        · simp [v724479, w581434]
        · simp [v724479, show (j : ℕ) ≠ i from fun e => hj (Fin.ext e)]
    have hcell : (fun _ => π (κ i)) ∈ (𝔟.v382616 g c.z c.R i).1 := by
      rw [← sub_sub_cancel (fun _ : Unit => κ i) (fun _ => π (κ i))]
      refine Submodule.sub_mem _ (Submodule.mem_sup_left hlead) (Submodule.mem_sup_right ?_)
      rw [← hc]; exact hπ.sub (κ i) w227262
    have w339905 : (fun _ => π (κ i)) ∈ (c.z'.step (((i : ℕ) : ℝ) - c.R)).1 := by
      rw [← neg_sub, ← hc]
      exact (Submodule.mem_inf.1 (hπ.mem (κ i))).2
    exact (le_iSup (fun j : Fin (2 * c.R + 1) => 𝔟.v382616 g c.z c.R j ⊓ c.z'.step (j - c.R))
      ⟨i, by omega⟩) (Submodule.mem_inf.2 ⟨hcell, w339905⟩)
  · have hm := hπ.mem (κ i)
    rw [w373909 c (m := c.R - i) (by omega)] at hm
    rw [(Submodule.mem_bot K).1 hm]; exact Submodule.zero_mem _

theorem w747182 (f : ℕ → ℝ) (N : ℕ) :
    ∑ d ∈ Finset.range N, ∑ i ∈ Finset.range (d + 1), f i = ∑ i ∈ Finset.range N, (N - i : ℝ) * f i := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [Finset.sum_range_succ, Nat.cast_succ, add_sub_right_comm _ (1 : ℝ), add_mul, one_mul,
      Finset.sum_add_distrib]
    ring

private theorem w220464 (k : ℕ) : ∑ i ∈ Finset.range k, ((k : ℝ) - i) = k * (k + 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [Finset.sum_range_succ, Nat.cast_succ, add_sub_right_comm _ (1 : ℝ), Finset.sum_add_distrib, ih,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    ring

variable {x : M.F} {R : ℕ}

private theorem w765906 (hx : w327685 x R) {a : ℝ} (ha : a ≤ -R) : x.step a = ⊤ :=
  top_unique (hx.2.1 ▸ x.anti ha)

private theorem w484826 (hx : w327685 x R) {N : ℕ} (hN : 2 * R ≤ N) :
    ∑ i ∈ Finset.range N, (N - i : ℝ) * w553964 (x.step (R - i)) =
      (w225675 x ^ 2 + (2 * (N - R) + 1) * x.v463997 + (N - R) * (N - R + 1) * M.v296260) / 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
  have htop : ∀ i : ℕ, w553964 (x.step (R - (2 * R + i : ℕ))) = M.v296260 := fun i => by
    rw [w765906 hx (by push_cast; linarith), w038050]; simp
  have w850081 := hx.w499633
  have w254702 := hx.w803044
  set A := ∑ i ∈ Finset.range (2 * R), w553964 (x.step (R - i))
  set B := ∑ i ∈ Finset.range (2 * R), (i : ℝ) * w553964 (x.step (R - i))
  have h1 : ∑ i ∈ Finset.range (2 * R), (((2 * R + k : ℕ) : ℝ) - i) * w553964 (x.step (R - i)) =
      (2 * R + k) * A - B := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by push_cast; ring
  have h2 : ∑ i ∈ Finset.range (2 * R), (2 * ((R : ℝ) - i) - 1) * w553964 (x.step (R - i)) =
      (2 * R - 1) * A - 2 * B := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h3 : ∑ i ∈ Finset.range k, (((2 * R + k : ℕ) : ℝ) - ((2 * R + i : ℕ) : ℝ)) *
      w553964 (x.step (R - (2 * R + i : ℕ))) = k * (k + 1) / 2 * M.v296260 := by
    simp only [htop]
    rw [← Finset.sum_mul, ← w220464 k]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by push_cast; ring
  rw [Finset.sum_range_add, h1, h3]
  push_cast
  linear_combination (-(2 * R + 2 * k + 1 : ℝ) / 2) * w850081 + (-1 / 2 : ℝ) * (w254702 + h2)

theorem w953085 (hx : w327685 x R) {N : ℕ} (hN : 2 * R ≤ N) :
    ∑ i ∈ Finset.range N, w553964 (x.step (R - i)) = x.v463997 + (N - R) * M.v296260 ∧
    ∑ i ∈ Finset.range N, (N - i : ℝ) * w553964 (x.step (R - i)) =
      (w225675 x ^ 2 + (2 * (N - R) + 1) * x.v463997 + (N - R) * (N - R + 1) * M.v296260) / 2 := by
  refine ⟨?_, w484826 hx hN⟩
  have h1 := w484826 hx (N := N + 1) (by omega)
  have h0 := w484826 hx hN
  have hN' : w553964 (x.step (R - N)) = M.v296260 := by
    have : (2 * R : ℝ) ≤ N := by exact_mod_cast hN
    rw [w765906 hx (by linarith), w038050]; simp
  have hs := w747182 (fun i => w553964 (x.step (R - i))) (N + 1)
  rw [Finset.sum_range_succ (fun d => ∑ i ∈ Finset.range (d + 1), w553964 (x.step (R - i))) N, w747182,
    Finset.sum_range_succ (fun i => w553964 (x.step (R - i))) N, hN'] at hs
  push_cast at h1 hs
  linarith

theorem w329158 (hx : w327685 x R) {a : ℝ} {s : ℕ} (ha : a + s = R) {n : ℕ} (hn : 2 * R ≤ n) :
    ∑ d ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (d + 1), w553964 (x.step (a - i)) ≤
      ((n + 2).choose 2 : ℕ) * M.v296260 - (n + 1) * w080701.w418327 x a + w080701.w287016 x a := by
  obtain rfl : a = R - s := by linarith
  rw [w747182 (fun i => w553964 (x.step (R - s - i))) (n + 1)]
  have hb := w484826 hx (N := s + (n + 1)) (by omega)
  rw [Finset.sum_range_add] at hb
  have ht : ∀ i ∈ Finset.range (n + 1),
      (((s + (n + 1) : ℕ) : ℝ) - ((s + i : ℕ) : ℝ)) * w553964 (x.step (R - ((s + i : ℕ) : ℝ))) =
        (((n + 1 : ℕ) : ℝ) - i) * w553964 (x.step (R - s - i)) := fun i _ => by
    push_cast; ring_nf
  rw [Finset.sum_congr rfl ht] at hb
  have hnn : 0 ≤ ∑ i ∈ Finset.range s, (((s + (n + 1) : ℕ) : ℝ) - i) * w553964 (x.step (R - i)) := by
    refine Finset.sum_nonneg fun i hi => mul_nonneg ?_ ENNReal.toReal_nonneg
    have : (i : ℝ) < s := by exact_mod_cast Finset.mem_range.1 hi
    push_cast; linarith
  rw [Nat.cast_choose_two, w080701.w418327, w080701.w287016]
  push_cast at hb hnn ⊢
  linear_combination hb + hnn

end w776451
end w357961.w904492
