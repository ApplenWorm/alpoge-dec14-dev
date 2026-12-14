module

public import P.M92157
public import P.M59895
import P.M13762
import P.M81776
import P.M48865

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace w357961.v174784
open Flat (w844658)

def w012116 (F F' : Flat) : Prop :=
  ∀ x : w048932 v297605, F'.val x = F.val { x with y := fun v => w375664 (x.y v) }

def w930260.w602114 (a : w930260) {M : Type} (S : Finset a.V) (c : ∀ v, a.X v → M) : Prop :=
  ∀ x, a.T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)

namespace w930260
variable (F : Flat) {G : ℝ} {a b c : w930260}

private theorem w254167 {V : Type} [Fintype V] [DecidableEq V] (y : V → v297605) : F.g y = w844658 y := by
  cases isEmpty_or_nonempty V
  · rw [v412880.g, F.w995867] <;> simp [Flat.w844658]
  · exact F.w385255 y

theorem w068577 (G : ℝ) (a : w930260) : 0 ≤ a.ex F G := by
  unfold ex; split_ifs <;> positivity

theorem w668142 (G : ℝ) (h : a.T ≠ 0) : a.ex F G = Real.exp (a.w830936 F / G) := by
  simp [ex, h]
theorem w920610 (G : ℝ) (h : a.T = 0) : a.ex F G = 0 := by
  simp [ex, h]

theorem w973259 (hG : 0 < G) {s : ℝ} (h : a.T ≠ 0 → b.T ≠ 0 ∧ a.w830936 F ≤ b.w830936 F + s) :
    a.ex F G ≤ b.ex F G * Real.exp (s / G) := by
  by_cases ha : a.T = 0
  · rw [w920610 F G ha]; exact mul_nonneg (w068577 F G b) (Real.exp_pos _).le
  obtain ⟨hb, hle⟩ := h ha
  rw [w668142 F G ha, w668142 F G hb, ← Real.exp_add, Real.exp_le_exp, ← add_div]
  gcongr

theorem w531486 (hG : 0 < G) (h : a.T ≠ 0 → b.T ≠ 0 ∧ a.w830936 F ≤ b.w830936 F) :
    a.ex F G ≤ b.ex F G := by
  simpa using w973259 F hG (s := 0) (by simpa using h)

theorem w522070 (G : ℝ) (h : a.T ≠ 0) : 0 < a.ex F G := by
  rw [w668142 F G h]; exact Real.exp_pos _
theorem w100590 (hG : 0 < G) {G' : ℝ} (hG' : 0 < G') (a : w930260) :
    a.ex F G' = a.ex F G ^ (G / G') := by
  by_cases ha : a.T = 0
  · rw [w920610 F _ ha, w920610 F _ ha, Real.zero_rpow (div_pos hG hG').ne']
  rw [w668142 F _ ha, w668142 F _ ha, ← Real.exp_mul]
  congr 1; field_simp

theorem w221883 (a : w930260) (c : ℝ) : (a.up c).w830936 F = a.w830936 F + c := by
  exact (add_assoc _ _ _).symm
theorem w079485 (a : w930260) (c : ℝ) : (a.up c).ex F G = Real.exp (c / G) * a.ex F G := by
  by_cases ha : a.T = 0
  · rw [w920610 F G ha, w920610 F G (a := a.up c) ha, mul_zero]
  rw [w668142 F G ha, w668142 F G (a := a.up c) ha, w221883, ← Real.exp_add, add_div,
    add_comm]

theorem w671985.v419109 (a : w930260) : a.w671985 a := Relation.ReflTransGen.refl
theorem w671985.trans (h : a.w671985 b) (h' : b.w671985 c) : a.w671985 c := Relation.ReflTransGen.trans h h'
theorem v155653.w373349 (h : a.v155653 b) : a.w671985 b := Relation.ReflTransGen.single h

theorem w671985.w071958 (h : b.V → a.V) (hy : ∀ v, b.y v = a.y (h v)) (f : ∀ v, a.X v → ℚ)
    (r : ∀ v, a.X (h v) → b.X v) (hT : ∀ z, a.T z = (∏ v, f v (z v)) * b.T fun v => r v (z (h v)))
    (hw : ∀ z, a.T z ≠ 0 → a.v764731 z ≤ b.v764731 fun v => r v (z (h v))) : a.w671985 b :=
  (w190916.v155653.w071958 h hy f r hT hw).w373349

private theorem w671985.both (h : a.w671985 b) (h0 : a.T ≠ 0) : b.T ≠ 0 ∧ a.w830936 F ≤ b.w830936 F := by
  induction h with
  | refl => exact ⟨h0, le_rfl⟩
  | tail _ hs ih =>
    exact ⟨w190916.v155653.v915263 hs ih.1, ih.2.trans (w190916.v155653.w015842 F hs ih.1)⟩

theorem w671985.w015842 (h : a.w671985 b) (h0 : a.T ≠ 0) : a.w830936 F ≤ b.w830936 F := (h.both F h0).2
theorem w671985.w222813 (h : a.w671985 b) (hG : 0 < G) : a.ex F G ≤ b.ex F G :=
  w531486 F hG (h.both F)
theorem w943908.w222813 (h : a.w943908 b) (hG : 0 < G) : a.ex F G ≤ b.ex F G :=
  w531486 F hG fun h0 =>
    ⟨w190916.w943908.v915263 h h0, w190916.w943908.w015842 F h h0⟩

theorem w498572 (ha : a.T ≠ 0) (hb : b.T ≠ 0) : (a.mul b).w830936 F = a.w830936 F + b.w830936 F :=
  w190916.w498572 F ha hb
theorem w354129 (a b : w930260) : (a.mul b).ex F G = a.ex F G * b.ex F G := by
  by_cases ha : a.T = 0
  · rw [w920610 F G ha, zero_mul, w920610]
    funext z; show a.T _ * b.T _ = (0 : ℚ); rw [ha]; exact zero_mul _
  by_cases hb : b.T = 0
  · rw [w920610 F G hb, mul_zero, w920610]
    funext z; show a.T _ * b.T _ = (0 : ℚ); rw [hb]; exact mul_zero _
  rw [w668142 F G ha, w668142 F G hb,
    w668142 F G (w190916.v930846 ha hb), w498572 F ha hb, add_div, Real.exp_add]

theorem w383758 {V : Type} [Fintype V] [DecidableEq V] (M : Type) [Fintype M] [Nonempty M]
    (y : V → v297605) : (v791575 M y).w830936 F = w844658 y * Real.log (Fintype.card M) := by
  classical
  have hT : (v791575 M y).T = w472680 univ := by
    funext (z : V → M); simp only [v791575, w472680]
    congr 1; exact propext ⟨fun h u _ v _ => h u v, fun h u v => h u (mem_univ _) v (mem_univ _)⟩
  have h0 : (v791575 M y).T ≠ 0 := Function.ne_iff.2 ⟨fun _ => Classical.arbitrary M,
    (by simp [hT, w472680] : (v791575 M y).T (fun _ => Classical.arbitrary M) = 1).trans_ne one_ne_zero⟩
  rw [w830936, show (v791575 M y).wt = 0 from rfl, w315049.w345339 _ h0, hT]
  exact (add_zero _).trans ((F.v791575 (A := M) y).trans (by rw [w254167]))

theorem w375358 {ι : Type} [Fintype ι] (a : w930260) (T : ι → (∀ v, a.X v) → ℚ) (hG : 0 < G)
    (h : w844658 a.y ≤ G) : (a.w488279 (∑ i, T i)).ex F G ≤ ∑ i, (a.w488279 (T i)).ex F G := by
  by_cases hs : ∑ i, T i = 0
  · exact (w920610 (a := a.w488279 _) F G hs).trans_le (sum_nonneg fun i _ => w068577 F G _)
  have e : ∀ U, U ≠ 0 → (a.w488279 U).ex F G =
      Real.exp ((w819932 F.tov412880 a.y).w167355 U a.wt / G) * Real.exp (a.w579066 / G) := fun U hU => by
    rw [w668142 F G hU, ← Real.exp_add, ← add_div]; rfl
  rw [e _ hs]
  refine (mul_le_mul_of_nonneg_right (w315049.w541328 _ T a.wt (by simpa [w819932, w254167] using h)
    hG hs) (Real.exp_pos _).le).trans ?_
  rw [sum_mul]
  refine (sum_le_sum fun m hm => (e _ (mem_filter.1 hm).2).ge).trans ?_
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => w068577 F G _

open Classical in
theorem w827031 {M : Type} [Fintype M] (a : w930260) (S : Finset a.V) (c : ∀ v, a.X v → M)
    (hc : a.w602114 S c) {v₀ : a.V} (h₀ : v₀ ∈ S) (hG : 0 < G) (h : G ≤ w844658 fun v : S => a.y v) :
    ∑ m, (a.w488279 fun x => if c v₀ (x v₀) = m then a.T x else 0).ex F G ≤ a.ex F G := by
  by_cases ha : a.T = 0
  · rw [w920610 F G ha]
    exact (sum_eq_zero fun m _ => w920610 F G (by
      funext x; show ite _ _ _ = (0 : ℚ); split_ifs <;> [exact congr_fun ha x; rfl])).le
  rw [w668142 F G ha, ← Fintype.sum_subtype_add_sum_subtype
    (fun m => (fun x => if c v₀ (x v₀) = m then a.T x else 0) = 0)]
  rw [Fintype.sum_eq_zero _ fun m => w920610 F G m.2, zero_add]
  exact (sum_congr rfl fun m _ => w668142 F G m.2).trans_le
    (w190916.w255350 F a S c hc h₀ hG h Subtype.val (fun i => i.2) Subtype.val_injective)

theorem w378895 {M Q : Type} [Fintype M] [Fintype Q] [DecidableEq Q] (a : w930260) (S : Finset a.V)
    (c : ∀ v, a.X v → M) (hc : a.w602114 S c) {v₀ : a.V} (h₀ : v₀ ∈ S) (q : Q → v297605) (hG : 0 < G) :
    (a.w426217 v₀ (c v₀) q).ex F G ≤ a.ex F G * Real.exp ((w844658 (Sum.elim (fun v : S => a.y v) q) -
      w844658 fun v : S => a.y v) * Real.log (Fintype.card M) / G) := by
  refine w973259 F hG fun h0 => ?_
  have ha : a.T ≠ 0 := fun ha => h0 (by
    funext z; unfold w426217; dsimp only; rw [ha]; split <;> rfl)
  exact ⟨ha, w190916.w269400 F a v₀ q c ha S hc h₀⟩

theorem w946311 {M Q : Type} [Fintype M] [Fintype Q] [DecidableEq Q] (a : w930260) (v₀ : a.V)
    (c : a.X v₀ → M) (q : Q → v297605) : a.w671985 (a.w426217 v₀ c q) :=
  (w190916.w530466 a v₀ c q).w373349

theorem w646654 {Γ M Q : Type} [Group Γ] [Fintype M] [MulAction Γ M]
    [MulAction.IsPretransitive Γ M] [Fintype Q] [DecidableEq Q] (a : w930260)
    (ρ : ∀ v, Γ →* Equiv.Perm (a.X v)) (hT : ∀ g x, a.T (fun v => ρ v g (x v)) = a.T x)
    (hw : ∀ v g x, a.wt v (ρ v g x) = a.wt v x) (v₀ : a.V) (c : a.X v₀ → M)
    (hc : ∀ g x, c (ρ v₀ g x) = g • c x) (q : Q → v297605) (hG : 0 < G) :
    a.ex F G * Real.exp ((w844658 (Sum.elim a.y q) - w844658 a.y) * Real.log (Fintype.card M) / G) ≤
      (a.w426217 v₀ c q).ex F G := by
  by_cases ha : a.T = 0
  · simpa [w920610 F G ha] using w068577 F G _
  obtain ⟨x, -⟩ := Function.ne_iff.1 ha
  have key := w190916.w331915 F a v₀ q (Function.update (fun _ _ => c (x v₀)) v₀ c) ρ ha
    hT hw (by simpa using hc)
  simp only [Function.update_self] at key
  rw [mul_comm, ← w079485]
  exact w531486 F hG fun _ =>
    ⟨w190916.v155653.v915263 (w190916.w530466 a v₀ c q) ha, by rw [w221883]; exact key⟩

theorem w262780 {M : Type} [Fintype M] (a : w930260) (v₀ : a.V) (c : a.X v₀ → M) (Y : M → w930260)
    (hY : ∀ m, (Y m).T ≠ 0) (hG : 0 < G) :
    (a.w998683 v₀ fun x => (Y (c x)).w830936 F).ex F G ≤ (a.v509552 v₀ c Y).ex F G := by
  by_cases ha : a.T = 0
  · rw [w920610 F G (a := a.w998683 _ _) ha]; exact w068577 F G _
  exact w531486 F hG fun _ =>
    ⟨w190916.w952209 v₀ c ha hY, w190916.w046692 F v₀ c ha hY⟩

open Classical in
theorem w318017 {M : Type} [Fintype M] (a : w930260) (S : Finset a.V) (c : ∀ v, a.X v → M)
    (hc : a.w602114 S c) {v₀ : a.V} (h₀ : v₀ ∈ S) (Y : M → w930260) (hY : ∀ m, (Y m).T ≠ 0) (hG : 0 < G) :
    (a.v509552 v₀ (c v₀) Y).ex F G ≤ (a.w998683 v₀ fun x => (Y (c v₀ x)).w830936 F).ex F G *
      Real.exp ((w844658 (Sum.elim (fun v : S => a.y v) fun p : Σ m, (Y m).V => (Y p.1).y p.2) -
        w844658 fun v : S => a.y v) * Real.log (Fintype.card M) / G) := by
  by_cases ha : a.T = 0
  · rw [w920610 F G (a := a.v509552 _ _ _) (by
    funext z; show a.T _ * _ = (0 : ℚ); rw [ha]; exact zero_mul _)]
    exact mul_nonneg (w068577 F G _) (Real.exp_pos _).le
  have hs := w190916.w744316 v₀ (c v₀) (fun p : Σ m, (Y m).V => (Y p.1).y p.2)
    fun x => (Y (c v₀ x)).w830936 F
  have h1 := w190916.v155653.v915263 (w190916.w530466 a v₀ (c v₀)
    fun p : Σ m, (Y m).V => (Y p.1).y p.2) ha
  refine (w531486 F hG fun _ => ⟨w190916.v155653.v915263 hs h1,
    (w190916.w186570 F v₀ (c v₀) ha hY).trans (w190916.v155653.w015842 F hs h1)⟩).trans
    (w378895 F (a.w998683 v₀ _) S c hc h₀ (fun p : Σ m, (Y m).V => (Y p.1).y p.2) hG)

theorem w289403 (a : w930260) (y y' : a.V → v297605) (w w' : ∀ v, a.X v → ℝ) (c c' : ℝ) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (hG : 0 < G) :
    (a.w511638 ((1 - θ) • y + θ • y') ((1 - θ) • w + θ • w') ((1 - θ) * c + θ * c')).ex F G ≤
      (a.w511638 y w c).ex F G ^ (1 - θ) * (a.w511638 y' w' c').ex F G ^ θ := by
  by_cases ha : a.T = 0
  · rw [show ∀ y w c, (a.w511638 y w c).ex F G = 0 from fun _ _ _ => w920610 F G ha]
    exact mul_nonneg (Real.rpow_nonneg (w068577 F G _) _) (Real.rpow_nonneg (w068577 F G _) _)
  have w573381 := (w332007 F ha).2 (Set.mem_univ (y, w)) (Set.mem_univ (y', w'))
    (sub_nonneg.2 hθ.2) hθ.1 (sub_add_cancel 1 θ)
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at w573381
  have E : ∀ y w c, (a.w511638 y w c).ex F G = Real.exp (((w819932 F.tov412880 y).w167355 a.T w + c) / G) :=
    fun _ _ _ => w668142 F G ha
  rw [E, E, E, ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add,
    Real.exp_le_exp, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
  gcongr ?_ / _
  linarith

theorem w535829 (hF : F.w735106) (a : w930260) {t : ℝ} (ht : 0 ≤ t) : (a.v563462 t).w830936 F = t * a.w830936 F := by
  rw [w830936, w830936, mul_add, ← w869051 F hF a.y a.wt ht]; rfl
theorem w069271 (hF : F.w735106) (a : w930260) {t : ℝ} (ht : 0 < t) :
    (a.v563462 t).ex F (t * G) = a.ex F G := by
  by_cases ha : a.T = 0
  · rw [w920610 F _ ha, w920610 F _ (a := a.v563462 t) ha]
  rw [w668142 F _ ha, w668142 F _ (a := a.v563462 t) ha, w535829 F hF a ht.le,
    mul_div_mul_left _ _ ht.ne']

theorem w006697 (a : w930260) (h : a.T ≠ 0) (c : v297605) : (a.shift c).w830936 F = a.w830936 F := by
  exact congrArg (· + a.w579066) (w841931 F a.y a.wt c)

theorem w260405 {F F' : Flat} (h : w012116 F F') (a : w930260) : a.w830936 F' = a.v388146.w830936 F := by
  simp only [w830936, v388146, w511638, w315049.w167355, w819932, h _]
  rfl
end w930260

theorem w410105 (F : Flat) (h : F.w735106) : ∃ F' : Flat, F'.w735106 ∧ w012116 F F' :=
  w732022 F h
theorem w012116.symm {F F' : Flat} (h : w012116 F F') : w012116 F' F := by
  intro x
  have r : ∀ p : v297605, w375664 (w375664 p) = p := fun p => by ext i; fin_cases i <;> simp [w375664]
  rw [h]; cases x; simp [r]

end w357961.v174784
