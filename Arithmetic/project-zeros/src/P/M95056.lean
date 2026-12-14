module

public import P.M01965
public import P.M87757
import P.M99043

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784
set_option linter.unusedSectionVars false
variable {V : Type} {w914793 Wo : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (w914793 v)]
  [∀ v, Fintype (Wo v)]

def w306939 {m : ℕ} (q : V → Fin m) (v : V) : V → Fin (m + 1) :=
  fun u => if u = v then (q u).castSucc else (q u).succ

abbrev v810589 (V : Type) [DecidableEq V] (m : ℕ) : Type :=
  {s : (V → Fin (m + 1)) × V // ¬ ∃ q : V → Fin m, w306939 q s.2 = s.1}

def w510113 (y : V → v297605) {m : ℕ} (s : (V → Fin (m + 1)) × V) : v297605 :=
  ∑ u, ((s.1 u : ℕ) : ℝ) • y u + y s.2

def w378154 (T : (∀ v, w914793 v × Wo v) → ℚ) (m R : ℕ) :
    w889322 (V → Fin m) ((∀ v, w914793 v) × Fin R) (∀ v, Wo v) (v810589 V m)
      fun s => w914793 s.1.2 × Wo s.1.2 :=
  fun z w x => ∏ t : V → Fin (m + 1), T fun v =>
    if h : ∃ q : V → Fin m, w306939 q v = t then ((z h.choose).1 v, w h.choose v)
    else x ⟨(t, v), h⟩

theorem w872924 {m : ℕ} (v : V) : Function.Injective fun q : V → Fin m => w306939 q v :=
  fun q q' h => funext fun u => by
    have := congrFun h u
    by_cases hu : u = v <;> simpa [w306939, hu] using this

instance [Nonempty V] (m : ℕ) : Nonempty (v810589 V m) :=
  ⟨⟨(fun _ => Fin.last m, Classical.arbitrary V), fun ⟨q, hq⟩ => by
    simpa [w306939, (Fin.castSucc_lt_last _).ne] using congrFun hq (Classical.arbitrary V)⟩⟩

theorem w171750 (m : ℕ) :
    Fintype.card (v810589 V m) * (m + 1) ≤ Fintype.card V ^ 2 * (m + 1) ^ Fintype.card V := by
  choose u hu using fun s : v810589 V m => show ∃ u, s.1.1 u = if u = s.1.2 then Fin.last m else 0 by
    by_contra h
    push_neg at h
    choose q hq using fun u =>
      show ∃ j : Fin m, (if u = s.1.2 then j.castSucc else j.succ) = s.1.1 u by
      have := h u
      split_ifs at this ⊢ <;> simpa [Fin.exists_castSucc_eq, Fin.exists_succ_eq]
    exact s.2 ⟨q, funext hq⟩
  have := Fintype.card_le_of_injective (fun p : v810589 V m × Fin (m + 1) =>
    ((p.1.1.2, u p.1), Function.update p.1.1.1 (u p.1) p.2)) fun ⟨s, j⟩ ⟨s', j'⟩ h => by
    simp only [Prod.mk.injEq] at h
    obtain ⟨⟨w573381, hus⟩, ht⟩ := h
    rw [hus] at ht
    refine Prod.ext (Subtype.ext (Prod.ext (funext fun w => ?_) w573381))
      (by simpa using congrFun ht (u s'))
    by_cases hw : w = u s'
    · have h1 := hu s
      rw [hus, w573381] at h1
      rw [hw, h1, hu]
    · simpa [hw] using congrFun ht w
  simpa [sq] using this

theorem w867040 (y : V → v297605) {m : ℕ} (s : (V → Fin (m + 1)) × V) :
    ‖w510113 y s‖ ≤ (m + 1) * ∑ u, ‖y u‖ := by
  rw [w510113, add_mul, one_mul, mul_sum]
  refine norm_add_le_of_le (norm_sum_le_of_le _ fun u _ => ?_)
    (single_le_sum (f := fun u => ‖y u‖) (fun _ _ => norm_nonneg _) (mem_univ _))
  rw [norm_smul, Real.norm_natCast]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (s.1 u).is_le) (norm_nonneg _)

section w044266
open w127556
variable {m : ℕ} {A : Type} [Fintype A] [DecidableEq A] {node : A → V → Fin m}

private def w673394 (node : A → V → Fin m) (t : V → Fin (m + 1)) (p : V × v445622 node) :
    v810589 V m ⊕ A :=
  if h : ∃ q : V → Fin m, w306939 q p.1 = t then .inr (p.2 h.choose) else .inl ⟨(t, p.1), h⟩

private theorem w719942 (q : V → Fin m) (v : V) (a : v445622 node) :
    w673394 node (w306939 q v) (v, a) = .inr (a q) := by
  have h : ∃ q', w306939 q' v = w306939 q v := ⟨q, rfl⟩
  simp only [w673394, dif_pos h]
  exact congrArg (fun b => Sum.inr (a b).1) (w872924 v h.choose_spec)

open Classical in
private theorem w988113 {B Z W P : Type} {X : P → Type} [Fintype B] [DecidableEq B]
    [Fintype Z] [Fintype W] (S : w889322 B Z W P X) {node : A → B} (a₀ : v445622 node)
    (x : ∀ p, w933840 X (fun _ : A => Z × W) p) :
    S.v276697 node x = if ∀ b a, node a = b → x (.inr a) = x (.inr (a₀ b)) then
      S (fun b => (x (.inr (a₀ b))).1) (fun b => (x (.inr (a₀ b))).2) fun v => x (.inl v)
    else 0 := by
  rw [w889322.v276697, ← Fintype.sum_prod_type',
    Fintype.sum_eq_single ((fun b => (x (.inr (a₀ b))).1), fun b => (x (.inr (a₀ b))).2)]
  · congr 1
    exact propext
      ⟨fun h b a ha => by subst ha; simpa using h a, fun h a => by simpa using h _ a rfl⟩
  · rintro ⟨z, w⟩ w713276
    refine if_neg fun h => w713276 ?_
    simp only [h, (a₀ _).2]

private theorem w632588 (T : (∀ v, w914793 v × Wo v) → ℚ) (R : ℕ)
    (hn : Function.Surjective node) :
    v949032 (w595371 (w127807 (X := fun _ _ => ∀ v, w914793 v × Wo v) fun t => w784104 (w673394 node t) T)
      (w127807 (X := fun _ _ => Fin R) fun q => w472680 (({a | node a = q} : Finset A).map .inr)))
      ((w378154 T m R).v276697 node) := by
  obtain ⟨a₀⟩ := w241977 hn
  have ha₀ b : node (a₀ b : A) = b := (a₀ b).2
  refine v949032.sub' (fun
    | .inl s => fun x => x.1 s.1.1 s.1.2
    | .inr a => fun x => ((fun v => (x.1 (w306939 (node a) v) v).1, x.2 (node a)),
        fun v => (x.1 (w306939 (node a) v) v).2)) fun x => ?_
  rw [w988113 _ a₀]
  simp only [w595371, w127807]
  split_ifs with hP
  · refine Eq.trans ?_ (mul_one _)
    congr 1
    · simp only [w378154]
      refine prod_congr rfl fun t _ => ?_
      rw [w784104, w001698 T a₀, if_pos]
      · congr 1
        funext v
        by_cases h : ∃ q, w306939 q v = t
        · rw [w673394, dif_pos h, dif_pos h]
          simp [ha₀, h.choose_spec]
        · rw [w673394, dif_neg h, dif_neg h]
      · intro v a
        by_cases h : ∃ q, w306939 q v = t
        · obtain ⟨q, rfl⟩ := h
          have := hP q (a q) (a q).2
          simp only [Prod.mk.injEq, funext_iff, w719942, (a q).2, ha₀] at this ⊢
          exact Prod.ext (this.1.1 v) (this.2 v)
        · simp [w673394, dif_neg h]
    · refine prod_eq_one fun q _ => ?_
      rw [w472680, if_pos]
      simp only [Finset.mem_map, Finset.mem_filter, mem_univ, true_and,
        Function.Embedding.inr_apply]
      rintro _ ⟨a, rfl, rfl⟩ _ ⟨a', ha', rfl⟩
      have h1 := hP _ a rfl
      have h2 := hP _ a' ha'
      simp only [Prod.mk.injEq, ha₀, ha'] at h1 h2
      rw [h1.1.2, h2.1.2]
  ·
    push_neg at hP
    obtain ⟨_, a, rfl, w713276⟩ := hP
    by_cases w573381 : ∀ v, (x (.inr a)).1 (w306939 (node a) v) v =
      (x (.inr (a₀ (node a)))).1 (w306939 (node a) v) v
    · refine mul_eq_zero_of_right _ (prod_eq_zero (mem_univ (node a)) ?_)
      rw [w472680, if_neg]
      intro h
      have hl := h (.inr a) (by simp) (.inr (a₀ (node a))) (by simp [ha₀])
      exact w713276 (by simp [ha₀, w573381, hl])
    · push_neg at w573381
      obtain ⟨v, w573381⟩ := w573381
      refine mul_eq_zero_of_left (prod_eq_zero (mem_univ (w306939 (node a) v)) ?_) _
      rw [w784104, w001698 T a₀, if_neg]
      intro h
      exact w573381 (by simpa [w719942] using h v (Function.update a₀ (node a) ⟨a, rfl⟩))

private theorem w846449 (G : Flat) {T : (∀ v, w914793 v × Wo v) → ℚ} (h0 : T ≠ 0) (R : ℕ)
    [Nonempty (Fin R)] (hn : Function.Surjective node) (y : v810589 V m → v297605) (pos : A → v297605) :
    ∑ t, G.val (w156992 (w598649 T (v445622 node)) (Sum.elim y pos ∘ w673394 node t)) +
      (∑ q, w772680 (v746049 node pos q)) * Real.log R ≤
        G.val (w156992 ((w378154 T m R).v276697 node) (Sum.elim y pos)) := by
  haveI := w241977 hn
  have h1 t : w784104 (w673394 node t) T ≠ 0 := w977284 _ h0
  have h2 q :
      w472680 (V := v810589 V m ⊕ A) (A := Fin R) (({a | node a = q} : Finset A).map .inr) ≠ 0 :=
    w842208 _
  refine le_trans ?_
    (G.mono _ _ _ (w632588 T R hn) (w085598 (w388647 h1) (w388647 h2)))
  rw [G.mul _ _ _ (w388647 h1) (w388647 h2), G.w127807 _ h1, G.w127807 _ h2, sum_mul]
  exact add_le_add (sum_le_sum fun t _ => w480544 G.tov412880 _ T _)
    (sum_congr rfl fun q _ => by rw [w227345 G hn, Fintype.card_fin]).le

private theorem w156443 (y : V → v297605) (pos : A → v297605) (p : V × v445622 node) :
    ∑ t, (Sum.elim (fun s : v810589 V m => w510113 y s.1) pos (w673394 node t p) -
      w510113 y (t, p.1)) =
      ∑ q, pos (p.2 q) - ∑ q : V → Fin m, ∑ u, ((q u : ℕ) + 1 : ℝ) • y u := by
  obtain ⟨v, a⟩ := p
  rw [← sum_sub_distrib]
  refine (Fintype.sum_of_injective _ (w872924 v) _ _ (fun t ht => ?_) fun q => ?_).symm
  · simp [w673394, fun q => mt (⟨q, ·⟩) ht]
  have e u : ((w306939 q v u : ℕ) : ℝ) • y u =
      ((q u : ℕ) + 1 : ℝ) • y u - if u = v then y u else 0 := by
    by_cases hu : u = v <;> simp [w306939, hu, add_smul]
  simp [w719942, w510113, e, sum_sub_distrib]

private theorem w397124 (G : Flat) {T : (∀ v, w914793 v × Wo v) → ℚ} (y : V → v297605) {c : ℝ}
    (w125360 : w449557 G T y c) (hn : Function.Surjective node) (pos : A → v297605) :
    (m + 1) ^ Fintype.card V * G.val (w156992 T y) + (∑ q, w772680 (v746049 node pos q)) * c ≤ ∑ t,
      G.val (w156992 (w598649 T (v445622 node))
        (Sum.elim (fun s => w510113 y s.1) pos ∘ w673394 node t)) := by
  haveI := w241977 hn
  set N : ℝ := (m + 1) ^ Fintype.card V with w070265
  have hN : 0 < N := by positivity
  set P : v297605 := ∑ q : V → Fin m, ∑ u, ((q u : ℕ) + 1 : ℝ) • y u with hP
  have h1 := w125360 (v445622 node) fun a => N⁻¹ • (∑ q, pos (a q) - P)
  have hk : Flat.w844658 (fun a : v445622 node => N⁻¹ • (∑ q, pos (a q) - P)) =
      N⁻¹ * ∑ q, w772680 (v746049 node pos q) := by
    simp_rw [smul_sub, sub_eq_add_neg]
    rw [w918952, w200280 _ (inv_nonneg.2 hN.le), w554825 hn]
  have hc : (Fintype.card (V → Fin (m + 1)) : ℝ) = N := by simp [w070265]
  have h2 := w902611 G (w598649 T (v445622 node))
    (fun t => Sum.elim (fun s : v810589 V m => w510113 y s.1) pos ∘ w673394 node t)
    (fun t => ∑ u, ((t u : ℕ) : ℝ) • y u) (fun p => y p.1 + N⁻¹ • (∑ q, pos (p.2 q) - P))
    fun p => by
      have e := w156443 y pos p
      simp only [Function.comp, w510113, sub_add_eq_sub_sub, sum_sub_distrib, sum_const,
        card_univ, ← Nat.cast_smul_eq_nsmul ℝ, hc] at e ⊢
      rw [smul_add, smul_smul, mul_inv_cancel₀ hN.ne', one_smul, hP, ← e]
      abel
  rw [hk] at h1
  have h3 := mul_le_mul_of_nonneg_left h1 hN.le
  rw [mul_add, mul_left_comm, mul_inv_cancel_left₀ hN.ne'] at h3
  rw [hc] at h2
  linarith

end w044266

theorem w362293 (G : Flat) [Nonempty V] {T : (∀ v, w914793 v × Wo v) → ℚ} (h0 : T ≠ 0) (y : V → v297605)
    {c : ℝ} (w125360 : w449557 G T y c) {R : ℕ} (hR : 0 < R)
    (hc : ∑ v, Real.log (Fintype.card (Wo v)) ≤ c + Real.log R) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ν > 0, ∃ u θ, (∀ b z, θ b z = 0 ∨ θ b z = 1) ∧ ((w378154 T m R).w857491 ν).v038025 u θ ≠ 0 ∧
      ν * ((m + 1) ^ Fintype.card V * G.val (w156992 T y) - ε) ≤
        G.val (w156992 (((w378154 T m R).w857491 ν).v038025 u θ) fun s => w510113 y s.1) := by
  haveI : Nonempty (Fin R) := ⟨⟨0, hR⟩⟩
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.1 h0
  have w918091 : w378154 T m R ≠ 0 := fun h => hx₀ <| by
    obtain ⟨t, -, ht⟩ := prod_eq_zero_iff.1 (congrFun (congrFun (congrFun h
      fun _ => (fun v => (x₀ v).1, ⟨0, hR⟩)) fun _ v => (x₀ v).2) fun s => x₀ s.1.2)
    convert ht using 2
    funext v
    split_ifs <;> rfl
  refine v569708 G w918091 _ _ (fun A _ _ node pos hn => ?_) hε
  rw [Fintype.card_pi, Nat.cast_prod, Real.log_prod fun v _ =>
    Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨(x₀ v).2⟩).ne']
  have w361248 : 0 ≤ ∑ b, w772680 (v746049 node pos b) :=
    sum_nonneg fun b _ => w849396 ((Set.toFinite {a | node a = b}).image pos).isBounded
  linarith [w397124 G y w125360 hn pos, w846449 G h0 R hn (fun s => w510113 y s.1) pos,
    mul_le_mul_of_nonneg_left hc w361248]

end w357961.v174784
