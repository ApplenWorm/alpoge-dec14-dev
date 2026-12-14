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

def w012116 (F F' : Flat) : Prop := ∀ x : w048932 v297605, F'.val x = F.val { x with y := fun v => w375664 (x.y v) }

def w930260.w602114 (a : w930260) {M : Type} (S : Finset a.V) (c : ∀ v, a.X v → M) : Prop :=
  ∀ x, a.T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)

namespace w930260
variable (F : Flat) {G : ℝ} {a b c : w930260}

theorem w068577 (G : ℝ) (a : w930260) : 0 ≤ a.ex F G := by
  unfold ex
  split_ifs
  exacts [le_rfl, (Real.exp_pos _).le]

theorem w668142 (G : ℝ) (h : a.T ≠ 0) : a.ex F G = Real.exp (a.w830936 F / G) := ite_eq_right h
theorem w920610 (G : ℝ) (h : a.T = 0) : a.ex F G = 0 := ite_eq_left h

theorem w973259 (hG : 0 < G) {s : ℝ} (h : a.T ≠ 0 → b.T ≠ 0 ∧ a.w830936 F ≤ b.w830936 F + s) :
    a.ex F G ≤ b.ex F G * Real.exp (s / G) := by
  by_cases h0 : a.T = 0
  · exact (w920610 F G h0).trans_le (mul_nonneg (w068577 F G b) (Real.exp_pos _).le)
  · rw [w668142 F G h0, w668142 F G (h h0).1, ← Real.exp_add, ← add_div]
    exact Real.exp_le_exp.2 (div_le_div_of_nonneg_right (h h0).2 hG.le)

theorem w531486 (hG : 0 < G) (h : a.T ≠ 0 → b.T ≠ 0 ∧ a.w830936 F ≤ b.w830936 F) : a.ex F G ≤ b.ex F G := by
  simpa using w973259 F hG (s := 0) (by simpa using h)

theorem w522070 (G : ℝ) (h : a.T ≠ 0) : 0 < a.ex F G := (Real.exp_pos _).trans_eq (w668142 F G h).symm
theorem w100590 (hG : 0 < G) {G' : ℝ} (hG' : 0 < G') (a : w930260) : a.ex F G' = a.ex F G ^ (G / G') := by
  by_cases h0 : a.T = 0
  · rw [w920610 F G h0, w920610 F G' h0, Real.zero_rpow (div_pos hG hG').ne']
  · rw [w668142 F G h0, w668142 F G' h0, ← Real.exp_mul, div_mul_div_cancel₀ hG.ne']

theorem w221883 (a : w930260) (c : ℝ) : (a.up c).w830936 F = a.w830936 F + c := (add_assoc ..).symm
theorem w079485 (a : w930260) (c : ℝ) : (a.up c).ex F G = Real.exp (c / G) * a.ex F G := by
  by_cases h0 : a.T = 0
  · rw [w920610 F G h0, w920610 F G (a := a.up c) h0, mul_zero]
  · rw [w668142 F G h0, w668142 F G (a := a.up c) h0, w221883, add_div, Real.exp_add, mul_comm]

theorem w671985.v419109 (a : w930260) : a.w671985 a := Relation.ReflTransGen.refl
theorem w671985.trans (h : a.w671985 b) (h' : b.w671985 c) : a.w671985 c := Relation.ReflTransGen.trans h h'
theorem v155653.w373349 (h : a.v155653 b) : a.w671985 b := Relation.ReflTransGen.single h

theorem w671985.w071958 (h : b.V → a.V) (hy : ∀ v, b.y v = a.y (h v)) (f : ∀ v, a.X v → ℚ)
    (r : ∀ v, a.X (h v) → b.X v) (hT : ∀ z, a.T z = (∏ v, f v (z v)) * b.T fun v => r v (z (h v)))
    (hw : ∀ z, a.T z ≠ 0 → a.v764731 z ≤ b.v764731 fun v => r v (z (h v))) : a.w671985 b :=
  v155653.w373349 (w190916.v155653.w071958 h hy f r hT hw)
theorem w671985.w015842 (h : a.w671985 b) (h0 : a.T ≠ 0) : a.w830936 F ≤ b.w830936 F := w190916.w671985.w015842 F h h0
theorem w671985.w222813 (h : a.w671985 b) (hG : 0 < G) : a.ex F G ≤ b.ex F G :=
  w531486 F hG fun h0 => ⟨w190916.w671985.v915263 h h0, w190916.w671985.w015842 F h h0⟩
theorem w943908.w222813 (h : a.w943908 b) (hG : 0 < G) : a.ex F G ≤ b.ex F G :=
  w531486 F hG fun h0 => ⟨w190916.w943908.v915263 h h0, w190916.w943908.w015842 F h h0⟩

theorem w498572 (ha : a.T ≠ 0) (hb : b.T ≠ 0) : (a.mul b).w830936 F = a.w830936 F + b.w830936 F := w190916.w498572 F ha hb
theorem w354129 (a b : w930260) : (a.mul b).ex F G = a.ex F G * b.ex F G := by
  by_cases ha : a.T = 0
  · rw [w920610 F G ha, zero_mul]
    exact w920610 F G (funext fun _ => mul_eq_zero_of_left (congrFun ha _) _)
  by_cases hb : b.T = 0
  · rw [w920610 F G hb, mul_zero]
    exact w920610 F G (funext fun _ => mul_eq_zero_of_right _ (congrFun hb _))
  rw [w668142 F G ha, w668142 F G hb, w668142 F G (w190916.v930846 ha hb), w498572 F ha hb, add_div,
    Real.exp_add]

theorem w383758 {V : Type} [Fintype V] [DecidableEq V] (M : Type) [Fintype M] [Nonempty M] (y : V → v297605) :
    (v791575 M y).w830936 F = w844658 y * Real.log (Fintype.card M) := by
  classical
  have hT : (v791575 M y).T = w472680 (A := M) univ := funext fun z : V → M => by
    by_cases h : ∀ u v, z u = z v
    · exact (ite_eq_left h).trans (ite_eq_left fun u _ v _ => h u v).symm
    · exact (ite_eq_right h).trans (ite_eq_right fun h' => h fun u v => h' u (mem_univ u) v (mem_univ v)).symm
  rw [← w190916.w385255 F, ← F.v791575, ← w250731, ← w315049.w345339 _ (w842208 _)]
  exact (add_zero _).trans (congrArg (fun T => (w819932 F.tov412880 y).w167355 (X := fun _ => M) T 0) hT)

theorem w375358 {ι : Type} [Fintype ι] (a : w930260) (T : ι → (∀ v, a.X v) → ℚ) (hG : 0 < G) (h : w844658 a.y ≤ G) :
    (a.w488279 (∑ i, T i)).ex F G ≤ ∑ i, (a.w488279 (T i)).ex F G := by
  classical
  by_cases h0 : ∑ i, T i = 0
  · exact (w920610 F G (a := a.w488279 _) h0).trans_le (sum_nonneg fun _ _ => w068577 ..)
  have h1 := mul_le_mul_of_nonneg_right
    ((w819932 F.tov412880 a.y).w541328 T a.wt ((w190916.w385255 F a.y).trans_le h) hG h0) (Real.exp_pos (a.w579066 / G)).le
  rw [← Real.exp_add, ← add_div, sum_mul, sum_filter] at h1
  refine (w668142 F G (a := a.w488279 _) h0).trans_le (h1.trans_eq (sum_congr rfl fun i _ => ?_))
  split_ifs with hi
  · rw [← Real.exp_add, ← add_div]
    exact (w668142 F G (a := a.w488279 _) hi).symm
  · exact (w920610 F G (a := a.w488279 _) (not_not.1 hi)).symm

open Classical in
theorem w827031 {M : Type} [Fintype M] (a : w930260) (S : Finset a.V) (c : ∀ v, a.X v → M) (hc : a.w602114 S c)
    {v₀ : a.V} (h₀ : v₀ ∈ S) (hG : 0 < G) (h : G ≤ w844658 fun v : S => a.y v) :
    ∑ m, (a.w488279 fun x => if c v₀ (x v₀) = m then a.T x else 0).ex F G ≤ a.ex F G := by
  set T : M → (∀ v, a.X v) → ℚ := fun m x => if c v₀ (x v₀) = m then a.T x else 0 with hT
  by_cases h0 : a.T = 0
  · refine (sum_eq_zero fun m _ => w920610 F G (funext fun x => ?_)).trans_le (w068577 ..)
    exact (ite_congr rfl (fun _ => congrFun h0 x) fun _ => rfl).trans (ite_self _)
  rw [w668142 F G h0, ← Fintype.sum_subtype_add_sum_subtype (T · ≠ 0),
    sum_eq_zero (s := (univ : Finset {m // ¬T m ≠ 0})) fun m _ => w920610 F G (not_not.1 m.2), add_zero]
  exact (sum_congr rfl fun m _ => w668142 F G m.2).trans_le
    (w190916.w255350 F a S c hc h₀ hG h (fun m : {m // T m ≠ 0} => m.1) (fun m => m.2) Subtype.val_injective)

theorem w378895 {M Q : Type} [Fintype M] [Fintype Q] [DecidableEq Q] (a : w930260) (S : Finset a.V)
    (c : ∀ v, a.X v → M) (hc : a.w602114 S c) {v₀ : a.V} (h₀ : v₀ ∈ S) (q : Q → v297605) (hG : 0 < G) :
    (a.w426217 v₀ (c v₀) q).ex F G ≤ a.ex F G *
      Real.exp ((w844658 (Sum.elim (fun v : S => a.y v) q) - w844658 fun v : S => a.y v) * Real.log (Fintype.card M) / G) :=
  w973259 F hG fun h => by
    classical
    obtain ⟨z, hz⟩ := Function.ne_iff.1 h
    have h0 : a.T ≠ 0 := Function.ne_iff.2 ⟨_, (ite_ne_right_iff.1 hz).2⟩
    exact ⟨h0, w190916.w269400 F a v₀ q c h0 S hc h₀⟩

theorem w946311 {M Q : Type} [Fintype M] [Fintype Q] [DecidableEq Q] (a : w930260) (v₀ : a.V) (c : a.X v₀ → M)
    (q : Q → v297605) : a.w671985 (a.w426217 v₀ c q) := v155653.w373349 (w190916.w530466 a v₀ c q)

theorem w646654 {Γ M Q : Type} [Group Γ] [Fintype M] [MulAction Γ M] [MulAction.IsPretransitive Γ M] [Fintype Q]
    [DecidableEq Q] (a : w930260) (ρ : ∀ v, Γ →* Equiv.Perm (a.X v)) (hT : ∀ g x, a.T (fun v => ρ v g (x v)) = a.T x)
    (hw : ∀ v g x, a.wt v (ρ v g x) = a.wt v x) (v₀ : a.V) (c : a.X v₀ → M) (hc : ∀ g x, c (ρ v₀ g x) = g • c x)
    (q : Q → v297605) (hG : 0 < G) :
    a.ex F G * Real.exp ((w844658 (Sum.elim a.y q) - w844658 a.y) * Real.log (Fintype.card M) / G) ≤
      (a.w426217 v₀ c q).ex F G := by
  rw [mul_comm, ← w079485]
  refine w531486 F hG fun h0 => ⟨w190916.v155653.v915263 (w190916.w530466 ..) h0, ?_⟩
  obtain ⟨x, -⟩ := Function.ne_iff.1 h0
  obtain ⟨c', rfl⟩ : ∃ c' : ∀ v, a.X v → M, c' v₀ = c :=
    ⟨Function.update (fun _ _ => c (x v₀)) v₀ c, Function.update_self ..⟩
  exact (w221883 ..).trans_le (w190916.w331915 F a v₀ q c' ρ h0 hT hw hc)

theorem w262780 {M : Type} [Fintype M] (a : w930260) (v₀ : a.V) (c : a.X v₀ → M) (Y : M → w930260)
    (hY : ∀ m, (Y m).T ≠ 0) (hG : 0 < G) :
    (a.w998683 v₀ fun x => (Y (c x)).w830936 F).ex F G ≤ (a.v509552 v₀ c Y).ex F G :=
  w531486 F hG fun h0 => ⟨w190916.w952209 v₀ c h0 hY, w190916.w046692 F v₀ c h0 hY⟩

open Classical in
theorem w318017 {M : Type} [Fintype M] (a : w930260) (S : Finset a.V) (c : ∀ v, a.X v → M) (hc : a.w602114 S c)
    {v₀ : a.V} (h₀ : v₀ ∈ S) (Y : M → w930260) (hY : ∀ m, (Y m).T ≠ 0) (hG : 0 < G) :
    (a.v509552 v₀ (c v₀) Y).ex F G ≤ (a.w998683 v₀ fun x => (Y (c v₀ x)).w830936 F).ex F G *
      Real.exp ((w844658 (Sum.elim (fun v : S => a.y v) fun p : Σ m, (Y m).V => (Y p.1).y p.2) - w844658 fun v : S => a.y v) *
        Real.log (Fintype.card M) / G) := by
  refine le_trans ?_ (w378895 F (a.w998683 v₀ fun x => (Y (c v₀ x)).w830936 F) S c hc h₀ _ hG)
  refine le_trans (w531486 F hG fun h => ?_) ((w190916.w744316 v₀ (c v₀) _ _).w373349.w222813 F hG)
  have h0 : a.T ≠ 0 := fun h0 => h (funext fun _ => mul_eq_zero_of_left (congrFun h0 _) _)
  have h1 := w190916.v155653.v915263 (w190916.w530466 a v₀ (c v₀) fun p : Σ m, (Y m).V => (Y p.1).y p.2) h0
  exact ⟨h1, w190916.w186570 F v₀ (c v₀) h0 hY⟩

theorem w289403 (a : w930260) (y y' : a.V → v297605) (w w' : ∀ v, a.X v → ℝ) (c c' : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hG : 0 < G) :
    (a.w511638 ((1 - θ) • y + θ • y') ((1 - θ) • w + θ • w') ((1 - θ) * c + θ * c')).ex F G ≤
      (a.w511638 y w c).ex F G ^ (1 - θ) * (a.w511638 y' w' c').ex F G ^ θ := by
  by_cases h0 : a.T = 0
  · exact (ite_eq_left h0).trans_le
      (mul_nonneg (Real.rpow_nonneg (w068577 ..) _) (Real.rpow_nonneg (w068577 ..) _))
  have h := (w332007 F h0).2 (Set.mem_univ (y, w)) (Set.mem_univ (y', w')) (sub_nonneg.2 hθ.2) hθ.1
    (sub_add_cancel ..)
  have hex (y w c) : (a.w511638 y w c).ex F G = Real.exp (((w819932 F.tov412880 y).w167355 a.T w + c) / G) := ite_eq_right h0
  rw [hex, hex, hex, ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add, div_mul_eq_mul_div, div_mul_eq_mul_div,
    ← add_div]
  refine Real.exp_le_exp.2 (div_le_div_of_nonneg_right ((add_le_add_left h _).trans_eq ?_) hG.le)
  simp only [smul_eq_mul]
  ring

theorem w535829 (hF : F.w735106) (a : w930260) {t : ℝ} (ht : 0 ≤ t) : (a.v563462 t).w830936 F = t * a.w830936 F :=
  (congrArg (· + t * a.w579066) (w869051 F hF a.y a.wt ht)).trans (mul_add ..).symm
theorem w069271 (hF : F.w735106) (a : w930260) {t : ℝ} (ht : 0 < t) : (a.v563462 t).ex F (t * G) = a.ex F G := by
  by_cases h0 : a.T = 0
  · rw [w920610 F G h0, w920610 F _ (a := a.v563462 t) h0]
  · rw [w668142 F G h0, w668142 F _ (a := a.v563462 t) h0, w535829 F hF a ht.le, mul_div_mul_left _ _ ht.ne']

theorem w006697 (a : w930260) (h : a.T ≠ 0) (c : v297605) : (a.shift c).w830936 F = a.w830936 F :=
  have _ := h
  congrArg (· + a.w579066) (w841931 F a.y a.wt c)

theorem w260405 {F F' : Flat} (h : w012116 F F') (a : w930260) : a.w830936 F' = a.v388146.w830936 F := by
  have h1 (n : ℕ) (R : (∀ v, Fin n → a.X v) → ℚ) : F'.val (w156992 R a.y) = F.val (w156992 R fun v => w375664 (a.y v)) := h _
  change _ = (w819932 F.tov412880 fun v => w375664 (a.y v)).w167355 a.T a.wt + a.w579066
  simp only [w830936, w315049.w167355, w250731, h1]
end w930260

theorem w410105 (F : Flat) (h : F.w735106) : ∃ F' : Flat, F'.w735106 ∧ w012116 F F' := w732022 F h
theorem w012116.symm {F F' : Flat} (h : w012116 F F') : w012116 F' F := fun x => by
  have h2 (p : v297605) : w375664 (w375664 p) = p := by
    ext i
    fin_cases i <;> simp [w375664]
  simp only [h _, h2]

end w357961.v174784
