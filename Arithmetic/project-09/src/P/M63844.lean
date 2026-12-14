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

theorem w615601 (m : ℤ) : ∃ π, v547096 c m π := by
  obtain ⟨π, idem, w775305, sum, w373349, up, -, keep⟩ := c.v420153
  have w576380 : ∀ i w, (π i).1 ((π i).1 w) = (π i).1 w := fun i w =>
    LinearMap.congr_fun (congrArg Subtype.val (idem i)) w
  have w830849 : ∀ i i', i ≠ i' → ∀ w, (π i).1 ((π i').1 w) = 0 := fun i i' h w =>
    LinearMap.congr_fun (congrArg Subtype.val (w775305 i i' h)) w
  have mem : ∀ i w, (fun _ => (π i).1 w) ∈ (w828377 c i).1 := fun i w => (w373349 i).le ⟨fun _ => w, trivial, rfl⟩
  have kill : ∀ i n : ℤ, i < n → ∀ w, (fun _ => w) ∈ (c.z.step n).1 → (π i).1 w = 0 := fun i n h w hw => by
    have : c.z.step n ≤ v945542 (1 - π i) ⊤ := (up n).trans_le <| iSup₂_le fun i' hi' => by
      rintro _ ⟨x, -, rfl⟩
      exact ⟨fun u => (π i').1 (x u), trivial, funext fun u => by simp [w830849 i i' (by omega)]⟩
    obtain ⟨x, -, e⟩ := this hw
    rw [← congrFun e ()]
    simp [w576380]
  refine ⟨(π m).1, mem m, fun w hw => ?_, fun w hw => ?_, fun w hw => kill m (m + 1) (by omega) w ?_,
    fun S hS w hw => (keep S).1 hS m ⟨_, hw, rfl⟩⟩
  · obtain ⟨x, -, e⟩ := (w373349 m).ge hw
    rw [← congrFun e ()]
    exact w576380 m _
  · have e : (fun _ : Unit => w - (π m).1 w) =
        ∑ i ∈ Finset.Icc (-(c.R : ℤ)) c.R, fun _ : Unit => (π i).1 (w - (π m).1 w) := by
      funext u
      simpa using (LinearMap.congr_fun (congrArg Subtype.val sum) (w - (π m).1 w)).symm
    rw [e]
    refine Submodule.sum_mem _ fun i _ => ?_
    rcases lt_trichotomy i m with h | rfl | h
    · rw [map_sub, kill i m h w hw, w830849 i m h.ne, sub_zero]
      exact Submodule.zero_mem _
    · rw [map_sub, w576380, sub_self]
      exact Submodule.zero_mem _
    · exact c.z.anti (by exact_mod_cast h) (mem i _).1
  · exact_mod_cast hw

theorem w860443 (m : ℤ) : c.z.step (m + 1) ⊓ w828377 c m = ⊥ := by
  obtain ⟨π, hπ⟩ := w615601 c m
  exact le_bot_iff.1 fun x hx => v860310.2 (funext fun _ => (hπ.fix _ hx.2).symm.trans (hπ.zero _ hx.1))

theorem w373909 {m : ℤ} (h : m < -c.R) : w828377 c m = ⊥ :=
  le_bot_iff.1 (inf_le_right.trans ((c.z'.anti (by exact_mod_cast (by omega : (c.R : ℤ) + 1 ≤ -m))).trans
    c.w318804.2.2.le))

theorem w969015 {T : M.Sub Unit} {Y : ℕ → M.Sub Unit} (N : ℕ) (hT : ∀ i < N, Y i ≤ T)
    (hY : ∀ i, Y i ≤ w828377 c (c.R - i)) : ∑ i ∈ Finset.range N, w553964 (Y i) ≤ w553964 T := by
  have h : ∀ n ≤ N, ∑ i ∈ Finset.range n, w553964 (Y i) ≤ w553964 (M := M) (T ⊓ c.z.step ((c.R - n : ℤ) + 1)) := by
    intro n hn
    induction n with
    | zero => simpa using w847496 _
    | succ n ih =>
      have h₁ := w863387 (M := M) (T ⊓ c.z.step ((c.R - n : ℤ) + 1)) (Y n)
      have h₂ : T ⊓ c.z.step ((c.R - n : ℤ) + 1) ⊓ Y n = ⊥ :=
        le_bot_iff.1 ((inf_le_inf inf_le_right (hY n)).trans (w860443 c _).le)
      have h₃ : T ⊓ c.z.step ((c.R - n : ℤ) + 1) ⊔ Y n ≤ T ⊓ c.z.step ((c.R - (n + 1 : ℕ) : ℤ) + 1) :=
        sup_le (inf_le_inf_left _ (c.z.anti (by push_cast; linarith)))
          (le_inf (hT n hn) ((hY n).trans (inf_le_left.trans (c.z.anti (by push_cast; linarith)))))
      rw [h₂, w629957] at h₁
      rw [Finset.sum_range_succ]
      linarith [ih (by omega), w168669 h₃]
  exact (h N le_rfl).trans (w168669 inf_le_left)

theorem w608974 {x : M.F} {R q : ℕ} (hx : w327685 x R) (hq : q ≠ 0) (m a : ℤ) :
    w828377 c m ⊓ x.step a ≤ (x ⊞₂ (q : ℝ≥0) • c.z').step (a - q * m : ℤ) := by
  rw [hx.w823686 (c.w318804.smul q)]
  refine le_iSup_of_le a (le_inf inf_le_right (inf_le_left.trans (inf_le_right.trans ?_)))
  rw [w560912.w927538 (by exact_mod_cast hq)]
  refine c.z'.anti (le_of_eq ?_)
  push_cast
  field_simp
  ring

theorem w581434 {q e : ℕ} (x : Fin e → M.W) (i : Fin q) :
    v089970 M.W (trunc K q e) x i = if h : (i : ℕ) < e then x ⟨i, h⟩ else 0 := by
  rw [w830422]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨i, h⟩ (fun j _ hj => by simp [trunc, Fin.ext_iff.not.1 hj.symm]) (by simp)]
    simp [trunc]
  · exact Finset.sum_eq_zero fun j _ => by rw [trunc, ite_eq_right (by omega), zero_smul]

theorem v547096.w600011 {𝔟 : w657597 M} {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {e : ℕ} {κ : Fin e → M.W}
    (hκ : v089970 M.W (w741098 g e) κ ∈ (𝔟.b e).1) {i : Fin e}
    (h : ∀ i' : Fin e, (fun _ => κ i') ∈ (c.z.step (c.R - i' + if (i' : ℕ) < i then 1 else 0)).1)
    {π} (hπ : v547096 c (c.R - i) π) : (fun _ => π (κ i)) ∈ (𝔟.w467236 g c).1 := by
  rcases lt_or_ge (2 * c.R) i with hi | hi
  · exact bot_le (a := 𝔟.w467236 g c) ((w373909 c (by omega)).le (hπ.mem _))
  have hcell : (fun _ => κ i) ∈ (𝔟.v382616 g c.z c.R i).1 := by
    refine le_sup_left (b := c.z.step (c.R - i + 1)) (a := v747052.Sub.map _ _) ⟨v089970 M.W (trunc K _ e) κ, ⟨?_, ?_⟩, ?_⟩
    · exact le_iSup (fun e => (((𝔟.b e).v663963 (w741098 g e)).map (trunc K (2 * c.R + 1) e) : M.Sub _)) e ⟨κ, hκ, rfl⟩
    · refine (w380618 _ _).2 fun i' => ?_
      rw [w581434]
      by_cases h₁ : (i' : ℕ) < e
      · rw [dite_eq_left h₁]
        exact h ⟨i', h₁⟩
      · rw [dite_eq_right h₁]
        exact Submodule.zero_mem _
    · funext _
      rw [w830422, Finset.sum_eq_single ⟨i, by omega⟩
        (fun j _ hj => by rw [v724479, ite_eq_right fun h => hj (Fin.ext h), zero_smul]) (by simp)]
      simp [v724479, w581434]
  rw [← w657597.w380531 hg 𝔟 c i hi] at hcell
  obtain ⟨y, hy, y', hy', e⟩ := v041526.1 hcell
  rw [← congrFun e (), Pi.add_apply, map_add, hπ.zero (y' ()) (by simpa using hy'), add_zero]
  exact hπ.keep _ (w657597.w112733 hg 𝔟 c) _ hy.1

theorem w747182 (f : ℕ → ℝ) (N : ℕ) :
    ∑ d ∈ Finset.range N, ∑ i ∈ Finset.range (d + 1), f i = ∑ i ∈ Finset.range N, (N - i : ℝ) * f i := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, Finset.sum_range_succ, ← add_assoc,
      ← Finset.sum_add_distrib]
    push_cast
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by ring
    · ring

variable {x : M.F} {R : ℕ}

theorem w953085 (hx : w327685 x R) {N : ℕ} (hN : 2 * R ≤ N) :
    ∑ i ∈ Finset.range N, w553964 (x.step (R - i)) = x.v463997 + (N - R) * M.v296260 ∧
    ∑ i ∈ Finset.range N, (N - i : ℝ) * w553964 (x.step (R - i)) =
      (w225675 x ^ 2 + (2 * (N - R) + 1) * x.v463997 + (N - R) * (N - R + 1) * M.v296260) / 2 := by
  induction N, hN using Nat.le_induction with
  | base =>
    have h₁ := hx.w499633
    have h₂ := hx.w803044
    have e : ∑ i ∈ Finset.range (2 * R), ((2 * R : ℕ) - i : ℝ) * w553964 (x.step (R - i)) =
        (∑ i ∈ Finset.range (2 * R), (2 * (R - i : ℝ) - 1) * w553964 (x.step (R - i)) +
          (2 * R + 1) * ∑ i ∈ Finset.range (2 * R), w553964 (x.step (R - i))) / 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by push_cast; ring
    rw [e, ← h₁, h₂]
    push_cast
    constructor <;> ring
  | succ N hN ih =>
    have top : w553964 (x.step (R - N)) = M.v296260 := by
      have : (2 * R : ℝ) ≤ N := by exact_mod_cast hN
      rw [top_unique (hx.2.1.ge.trans (x.anti (by linarith)))]
      rfl
    rw [← w747182] at ih ⊢
    rw [Finset.sum_range_succ _ N, Finset.sum_range_succ _ N, Finset.sum_range_succ _ N, ih.1, ih.2, top]
    push_cast
    constructor <;> ring

theorem w329158 (hx : w327685 x R) {a : ℝ} {s : ℕ} (ha : a + s = R) {n : ℕ} (hn : 2 * R ≤ n) :
    ∑ d ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (d + 1), w553964 (x.step (a - i)) ≤
      ((n + 2).choose 2 : ℕ) * M.v296260 - (n + 1) * w080701.w418327 x a + w080701.w287016 x a := by
  have h := (w953085 hx (N := s + (n + 1)) (by omega)).2
  have h₀ : 0 ≤ ∑ i ∈ Finset.range s, ((s + (n + 1) : ℕ) - i : ℝ) * w553964 (x.step (R - i)) :=
    Finset.sum_nonneg fun i hi => mul_nonneg
      (sub_nonneg.2 (by have := Finset.mem_range.1 hi; exact_mod_cast (by omega))) (w847496 _)
  have e : ∑ i ∈ Finset.range (n + 1), ((s + (n + 1) : ℕ) - (s + i : ℕ) : ℝ) * w553964 (x.step (R - (s + i : ℕ))) =
      ∑ i ∈ Finset.range (n + 1), ((n + 1 : ℕ) - i : ℝ) * w553964 (x.step (a - i)) :=
    Finset.sum_congr rfl fun i _ => by
      rw [show (R - (s + i : ℕ) : ℝ) = a - i by push_cast; linarith]
      push_cast
      ring
  rw [Finset.sum_range_add, e, ← ha] at h
  rw [← ha] at h₀
  rw [w747182, Nat.cast_choose_two, w080701.w418327, w080701.w287016]
  push_cast at h h₀ ⊢
  linarith

end w776451
end w357961.w904492
