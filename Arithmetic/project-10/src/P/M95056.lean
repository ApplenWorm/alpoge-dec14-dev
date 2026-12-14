module

public import P.M01965
public import P.M87757
import P.M99043

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784
set_option linter.unusedSectionVars false
variable {V : Type} {w914793 Wo : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (w914793 v)] [∀ v, Fintype (Wo v)]

def w306939 {m : ℕ} (q : V → Fin m) (v : V) : V → Fin (m + 1) :=
  fun u => if u = v then (q u).castSucc else (q u).succ

abbrev v810589 (V : Type) [DecidableEq V] (m : ℕ) : Type :=
  {s : (V → Fin (m + 1)) × V // ¬ ∃ q : V → Fin m, w306939 q s.2 = s.1}

def w510113 (y : V → v297605) {m : ℕ} (s : (V → Fin (m + 1)) × V) : v297605 := ∑ u, ((s.1 u : ℕ) : ℝ) • y u + y s.2

def w378154 (T : (∀ v, w914793 v × Wo v) → ℚ) (m R : ℕ) :
    w889322 (V → Fin m) ((∀ v, w914793 v) × Fin R) (∀ v, Wo v) (v810589 V m) fun s => w914793 s.1.2 × Wo s.1.2 :=
  fun z w x => ∏ t : V → Fin (m + 1), T fun v =>
    if h : ∃ q : V → Fin m, w306939 q v = t then ((z h.choose).1 v, w h.choose v) else x ⟨(t, v), h⟩

theorem w872924 {m : ℕ} (v : V) : Function.Injective fun q : V → Fin m => w306939 q v := by
  intro q q' h
  funext u
  have hu := congrFun h u
  by_cases huv : u = v <;> simpa [w306939, huv] using hu

private theorem w774896 {m : ℕ} {t : V → Fin (m + 1)} {v : V}
    (h : ∀ u, t u ≠ if u = v then Fin.last m else 0) : ∃ q : V → Fin m, w306939 q v = t := by
  have hq : ∀ u, ∃ i : Fin m, (if u = v then i.castSucc else i.succ) = t u := fun u => by
    have hu := h u
    split_ifs at hu ⊢
    exacts [Fin.exists_castSucc_eq.2 hu, Fin.exists_succ_eq.2 hu]
  choose q hq using hq
  exact ⟨q, funext hq⟩

instance [Nonempty V] (m : ℕ) : Nonempty (v810589 V m) :=
  ⟨⟨(fun _ => Fin.last m, Classical.arbitrary V), fun ⟨q, hq⟩ => by
    simpa [w306939, (Fin.castSucc_lt_last _).ne] using congrFun hq (Classical.arbitrary V)⟩⟩

theorem w171750 (m : ℕ) :
    Fintype.card (v810589 V m) * (m + 1) ≤ Fintype.card V ^ 2 * (m + 1) ^ Fintype.card V := by
  have hu : ∀ s : v810589 V m, ∃ u, s.1.1 u = if u = s.1.2 then Fin.last m else 0 := fun s => by
    by_contra h
    exact s.2 (w774896 (not_exists.1 h))
  choose u hu using hu
  let f : v810589 V m × Fin (m + 1) → (V × V) × (V → Fin (m + 1)) := fun p =>
    ((p.1.1.2, u p.1), Function.update p.1.1.1 (u p.1) p.2)
  have hf : Function.Injective f := by
    rintro ⟨s, j⟩ ⟨s', j'⟩ h
    simp only [f, Prod.mk.injEq] at h
    obtain ⟨⟨w573381, w391890⟩, ht⟩ := h
    rw [← w391890] at ht
    refine Prod.ext (Subtype.ext (Prod.ext (funext fun w => ?_) w573381)) (by simpa using congrFun ht (u s))
    by_cases hw : w = u s
    · rw [hw, hu s, w573381, w391890, hu s']
    · simpa [hw] using congrFun ht w
  simpa [sq] using Fintype.card_le_of_injective f hf

theorem w867040 (y : V → v297605) {m : ℕ} (s : (V → Fin (m + 1)) × V) :
    ‖w510113 y s‖ ≤ (m + 1) * ∑ u, ‖y u‖ := by
  have h1 : ‖∑ u, ((s.1 u : ℕ) : ℝ) • y u‖ ≤ m * ∑ u, ‖y u‖ := by
    rw [mul_sum]
    refine norm_sum_le_of_le _ fun u _ => ?_
    rw [norm_smul, Real.norm_natCast]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (s.1 u).is_le) (norm_nonneg _)
  have h2 := single_le_sum (f := fun u => ‖y u‖) (fun _ _ => norm_nonneg _) (mem_univ s.2)
  exact (norm_add_le _ _).trans (by linarith)

section w044266
open w127556
variable {m : ℕ} {A : Type} [Fintype A] [DecidableEq A] {node : A → V → Fin m}

private def w673394 (node : A → V → Fin m) (t : V → Fin (m + 1)) (p : V × v445622 node) : v810589 V m ⊕ A :=
  if h : ∃ q : V → Fin m, w306939 q p.1 = t then .inr (p.2 h.choose) else .inl ⟨(t, p.1), h⟩

private theorem w719942 (q : V → Fin m) (v : V) (a : v445622 node) :
    w673394 node (w306939 q v) (v, a) = .inr (a q) := by
  have h : ∃ q' : V → Fin m, w306939 q' v = w306939 q v := ⟨q, rfl⟩
  rw [w673394, dite_eq_left h, w872924 v h.choose_spec]

private theorem w137678 (s : v810589 V m) (a : v445622 node) : w673394 node s.1.1 (s.1.2, a) = .inl s :=
  dite_eq_right s.2

open Classical in
private theorem w988113 {B Z W P : Type} {X : P → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W]
    (S : w889322 B Z W P X) {node : A → B} (a₀ : v445622 node) (x : ∀ p, w933840 X (fun _ : A => Z × W) p) :
    S.v276697 node x = if ∀ b a, node a = b → x (.inr a) = x (.inr (a₀ b)) then
      S (fun b => (x (.inr (a₀ b))).1) (fun b => (x (.inr (a₀ b))).2) fun v => x (.inl v) else 0 := by
  rw [w889322.v276697, ← Fintype.sum_prod_type',
    Fintype.sum_eq_single (fun b => (x (.inr (a₀ b))).1, fun b => (x (.inr (a₀ b))).2)]
  · congr 1
    exact propext ⟨fun h b a ha => ha ▸ h a, fun h a => h _ a rfl⟩
  · intro w174216 hzw
    refine ite_eq_right fun h => hzw ?_
    have hb : ∀ b, x (.inr (a₀ b)) = (w174216.1 b, w174216.2 b) := fun b => by simpa only [(a₀ b).2] using h (a₀ b)
    simp only [hb]

private theorem w632588 (T : (∀ v, w914793 v × Wo v) → ℚ) (R : ℕ) (hn : Function.Surjective node) :
    v949032 (w595371 (w127807 (X := fun _ _ => ∀ v, w914793 v × Wo v) fun t => w784104 (w673394 node t) T)
      (w127807 (X := fun _ _ => Fin R) fun q => w472680 (({a | node a = q} : Finset A).map .inr)))
      ((w378154 T m R).v276697 node) := by
  classical
  obtain ⟨a₀⟩ := w241977 hn
  refine v949032.sub' (fun p x => match p with
    | .inl s => x.1 s.1.1 s.1.2
    | .inr a => ((fun v => (x.1 (w306939 (node a) v) v).1, x.2 (node a)), fun v => (x.1 (w306939 (node a) v) v).2))
    fun z => ?_
  simp only [w988113 _ a₀, w595371, w127807, w784104, w001698 T a₀, w472680, Fintype.prod_ite_zero, prod_const_one,
    ite_zero_mul_ite_zero, mul_one, fun q => (a₀ q).2, forall_mem_map, mem_filter, mem_univ, true_and,
    Function.Embedding.inr_apply]
  refine if_congr ⟨fun h q a ha => ?_, fun h => ⟨fun t v a => ?_, fun q a ha a' ha' => ?_⟩⟩
    (prod_congr rfl fun t _ => congrArg T (funext fun v => ?_)) rfl
  ·
    have w068746 : ∀ v, (z (.inr a)).1 (w306939 q v) v = (z (.inr (a₀ q))).1 (w306939 q v) v := fun v => by
      simpa only [w719942, Function.update_self] using h.1 (w306939 q v) v (Function.update a₀ q ⟨a, ha⟩)
    simp only [ha, w068746, h.2 q a ha _ (a₀ q).2]
  · by_cases ht : ∃ q : V → Fin m, w306939 q v = t
    · obtain ⟨q, rfl⟩ := ht
      have hq := h q (a q) (a q).2
      simp only [(a q).2, Prod.mk.injEq] at hq
      rw [w719942, w719942]
      exact Prod.ext (congrFun hq.1.1 v) (congrFun hq.2 v)
    · rw [w137678 ⟨(t, v), ht⟩, w137678 ⟨(t, v), ht⟩]
  · have h1 := congrArg (·.1.2) (h q a ha)
    have h2 := congrArg (·.1.2) (h q a' ha')
    simp only [ha, ha'] at h1 h2
    exact h1.trans h2.symm
  · by_cases ht : ∃ q : V → Fin m, w306939 q v = t
    · simp only [w673394, dite_eq_left ht, ht.choose_spec]
    · simp only [w673394, dite_eq_right ht]

private theorem w846449 (G : Flat) {T : (∀ v, w914793 v × Wo v) → ℚ} (h0 : T ≠ 0) (R : ℕ) [Nonempty (Fin R)]
    (hn : Function.Surjective node) (y : v810589 V m → v297605) (pos : A → v297605) :
    ∑ t, G.val (w156992 (w598649 T (v445622 node)) (Sum.elim y pos ∘ w673394 node t)) +
      (∑ q, w772680 (v746049 node pos q)) * Real.log R ≤ G.val (w156992 ((w378154 T m R).v276697 node) (Sum.elim y pos)) := by
  have := w241977 hn
  refine le_trans ?_ (G.v163401 (w632588 T R hn) _)
  rw [G.mul _ _ _ (w388647 fun t => w977284 _ h0) (w388647 fun q => w842208 _),
    G.w127807 _ fun t => w977284 _ h0, G.w127807 _ fun q => w842208 _, sum_mul]
  refine add_le_add (sum_le_sum fun t _ => w480544 _ _ _ _) (le_of_eq (sum_congr rfl fun q _ => ?_))
  rw [w227345 G hn, Fintype.card_fin]

private theorem w464124 (y : V → v297605) (q : V → Fin m) (v : V) :
    w510113 y (w306939 q v, v) = ∑ u, ((q u : ℕ) + 1 : ℝ) • y u := by
  rw [w510113, ← add_sum_erase _ _ (mem_univ v), ← add_sum_erase _ _ (mem_univ v), add_right_comm, add_smul,
    one_smul]
  simp only [w306939, ite_true, Fin.val_castSucc, add_right_inj]
  exact sum_congr rfl fun u hu => by simp [ne_of_mem_erase hu]

private theorem w156443 (y : V → v297605) (pos : A → v297605) (p : V × v445622 node) :
    ∑ t, (Sum.elim (fun s : v810589 V m => w510113 y s.1) pos (w673394 node t p) - w510113 y (t, p.1)) =
      ∑ q, pos (p.2 q) - ∑ q : V → Fin m, ∑ u, ((q u : ℕ) + 1 : ℝ) • y u := by
  rw [← sum_sub_distrib]
  refine (Fintype.sum_of_injective _ (w872924 p.1) _ _ (fun t ht => ?_) fun q => ?_).symm
  · rw [w137678 ⟨(t, p.1), ht⟩, Sum.elim_inl, sub_self]
  · rw [w719942, w464124, Sum.elim_inr]

private theorem w397124 (G : Flat) {T : (∀ v, w914793 v × Wo v) → ℚ} (y : V → v297605) {c : ℝ} (w125360 : w449557 G T y c)
    (hn : Function.Surjective node) (pos : A → v297605) :
    (m + 1) ^ Fintype.card V * G.val (w156992 T y) + (∑ q, w772680 (v746049 node pos q)) * c ≤ ∑ t,
      G.val (w156992 (w598649 T (v445622 node)) (Sum.elim (fun s => w510113 y s.1) pos ∘ w673394 node t)) := by
  have := w241977 hn
  obtain ⟨N, hN⟩ : ∃ N : ℝ, (Fintype.card (V → Fin (m + 1)) : ℝ) = N := ⟨_, rfl⟩
  have w595136 : 0 < N := hN ▸ Nat.cast_pos.2 Fintype.card_pos
  let k : v445622 node → v297605 := fun a =>
    N⁻¹ • (∑ q, pos (a q) + -∑ q : V → Fin m, ∑ u, ((q u : ℕ) + 1 : ℝ) • y u)
  have hk : N * Flat.w844658 k = ∑ q, w772680 (v746049 node pos q) := by
    rw [w200280 _ (inv_pos.2 w595136).le, w918952, w554825 hn, mul_inv_cancel_left₀ w595136.ne']
  refine le_trans ?_ (w902611 G _ _ (fun t => ∑ u, ((t u : ℕ) : ℝ) • y u) (fun p => y p.1 + k p.2) fun p => ?_)
  · rw [← hk, hN, show (m + 1 : ℝ) ^ Fintype.card V = N by simp [← hN]]
    linarith [mul_le_mul_of_nonneg_left (w125360 _ k) w595136.le]
  · rw [hN, smul_add, smul_inv_smul₀ w595136.ne', ← sub_eq_add_neg, ← w156443, ← hN, Nat.cast_smul_eq_nsmul,
      ← card_univ, ← sum_const, ← sum_add_distrib]
    exact sum_congr rfl fun t _ => by rw [w510113, Function.comp_apply]; abel

end w044266

theorem w362293 (G : Flat) [Nonempty V] {T : (∀ v, w914793 v × Wo v) → ℚ} (h0 : T ≠ 0) (y : V → v297605) {c : ℝ}
    (w125360 : w449557 G T y c) {R : ℕ} (hR : 0 < R)
    (hc : ∑ v, Real.log (Fintype.card (Wo v)) ≤ c + Real.log R) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ν > 0, ∃ u θ, (∀ b z, θ b z = 0 ∨ θ b z = 1) ∧ ((w378154 T m R).w857491 ν).v038025 u θ ≠ 0 ∧
      ν * ((m + 1) ^ Fintype.card V * G.val (w156992 T y) - ε) ≤
        G.val (w156992 (((w378154 T m R).w857491 ν).v038025 u θ) fun s => w510113 y s.1) := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  have hR' : Nonempty (Fin R) := ⟨⟨0, hR⟩⟩
  have w713276 : w378154 T m R ≠ 0 := by
    refine Function.ne_iff.2 ⟨fun _ => (fun v => (x v).1, ⟨0, hR⟩), Function.ne_iff.2 ⟨fun _ v => (x v).2,
      Function.ne_iff.2 ⟨fun s => x s.1.2, ?_⟩⟩⟩
    simpa [w378154] using hx
  refine v569708 G w713276 _ _ (fun A _ _ node pos hn => ?_) hε
  have w463900 : Real.log (Fintype.card (∀ v, Wo v)) = ∑ v, Real.log (Fintype.card (Wo v)) := by
    rw [Fintype.card_pi, Nat.cast_prod, Real.log_prod fun v _ =>
      Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨(x v).2⟩).ne']
  have w817660 : 0 ≤ ∑ q, w772680 (v746049 node pos q) :=
    sum_nonneg fun q _ => w849396 ((Set.toFinite _).image _).isBounded
  have w128125 := mul_le_mul_of_nonneg_left hc w817660
  have w728137 := w846449 G h0 R hn (fun s => w510113 y s.1) pos
  have w927450 := w397124 G y w125360 hn pos
  rw [w463900]
  linarith

end w357961.v174784
