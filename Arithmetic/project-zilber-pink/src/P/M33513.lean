import P.M13933
import P.M02817
import P.M26660

set_option autoImplicit false
noncomputable section
namespace w175273.N
open Matrix Complex Filter Topology Metric MvPolynomial w581521 w581521.N w581521.N.w019269 w892357
open w810138 (w300491 v460876 w613553 w478944 w890648 v886128)
open w810138.v028199 (w745872)
open w810138.v028199.w123946 (w732858)
open w581521.N.w082629 (w657071)
open w581521.N.w593959 (v674267 v579514)
open w228282.N (w996675)
variable {g r : ℕ} {B : w892357 g} {α β : Type}

abbrev w529675 (B : w892357 g) (r : ℕ) := ((w613553 (g + r) × w613553 (g + r)) × w613553 (g + r) × w613553 (g + r)) ⊕ Fin B.E.n × Fin B.E.n
def w951490 {R : Type} (d : w529675 B r → R) : w427199 B.E.n R := of fun i j => d (.inr (i, j))
def w879198 (μ : ℕ × ℕ) (d : w529675 B r → ℂ) (T : w300491 (g + r)) : Prop :=
  w228282.w439201 (w996675 fun e => d (.inl e)) T ≤ μ.1 ∧ w228282.w928543 (w996675 fun e => d (.inl e)) T ≤ μ.2
def w287700 (μ : ℕ × ℕ) (d : w529675 B r → ℂ) (x : B.P r) : Prop := w879198 μ d x.1 ∧ B.E.w746031 (w951490 d) (B.v687841 x)
def w965329 (l : B.L r) (x : B.P r) : ℕ × ℕ := (w228282.w439201 (w228282.v015092 l.1) x.1, w228282.w928543 (w228282.v015092 l.1) x.1)
structure w704127 (l : B.L r) (Y : ℝ) (v : w529675 B r → ℤ) : Prop where
  w236842 : ∀ e, |(v e : ℝ)| ≤ Y
  sp : (w996675 fun e => (v (.inl e) : ℂ)) = w228282.v015092 l.1
  du : ∃ L : w613553 (g + r) × w613553 (g + r) → v460876 (g + r) ℤ, (∀ k i j, |(L k i j : ℝ)| ≤ Y) ∧
    ∀ W, W ∈ w228282.v015092 l.1 ↔ ∀ k, (w228282.toC (v886128 (L k)) * W).trace = 0
  pj : ∃ N, B.E.v547096 l.2 N (w951490 v)
theorem w938328 (a : w481439) (b : w037870) {l : B.L r} {Y v} (h : w704127 l Y v) {p x : B.P r} (hp : w668408 l p) (hx : x ∈ B.X r) :
    w287700 (w965329 l p) (fun e => v e) x ↔ w668408 l x := by
  obtain ⟨N, pj⟩ := h.pj
  refine and_congr (by rw [w879198, h.sp]; exact (((a.l.w098096 g r).1 _ _ hp.1).1 _ hx.1).symm)
    (((b.w924829 _ _ _ (w747705.w405687 hp.2)).2.2.2.2.2.2.2.2 N _ pj _ (w105584 hx)).trans ⟨fun u => ?_, w747705.w405687⟩)
  exact ((b.w811016 _ _ _).1 hp.2).1 _ (w747705.w784722 b.w924829 b.w497427 hp.2 u)

abbrev w387038 (α β : Type) (δ : ℕ) := {f : β → MvPolynomial α ℂ // ∀ k, ∃ e ≤ δ, (f k).IsHomogeneous e}
variable (Θ : B.P r → α → ℂ) {δ : ℕ}
def w947202 (c : ℝ) (f : w387038 α β δ) (Y : ℝ) (p : B.P r) (l : B.L r) : Prop :=
  (∀ k, eval (Θ p) (f.1 k) = 0) ∧ w228282.w869835 c p.1 ∧ w668408 l p ∧ ∃ v, w704127 l Y v
def v949032 (f : w387038 α β δ) (p : B.P r) (l : B.L r) : Prop := ∃ (Y : ℝ) (v : w529675 B r → ℤ) (p' : B.P r) (x : ℂ → B.P r) (d : ℂ → w529675 B r → ℂ),
  w704127 l Y v ∧ w668408 l p' ∧ w676963 x ∧ x 0 = p ∧ w810138.w750543 d ∧ (d 0 = fun e => (v e : ℂ)) ∧ w890648 1 d ∧
    ∀ t ∈ ball (0 : ℂ) 1, (∀ k, eval (Θ (x t)) (f.1 k) = 0) ∧ w287700 (w965329 l p') (d t) (x t)
variable {Θ}
theorem w924737 (f : w387038 α β δ) {x y : α → ℂ} (h : w478944 x y) : (∀ k, eval x (f.1 k) = 0) ↔ ∀ k, eval y (f.1 k) = 0 := by
  obtain ⟨s, s0, rfl⟩ := h
  refine forall_congr' fun k => ?_
  obtain ⟨e, -, u⟩ := f.2 k
  rw [w082629.hom u, mul_eq_zero, or_iff_right (pow_ne_zero _ s0)]
theorem w261230 {D : w063846} {u v G G' : w427199 D.n ℂ} (a : v298013 D G) (a' : v298013 D G') (e : G' = u * G) (c : u * v = v * u) :
    v674267 G' * v * G' = v674267 G * v * G := by
  refine w700275 a'.1.ne_zero ?_
  rw [← mul_assoc, ← mul_assoc, v579514 a', one_mul, e, mul_assoc u, ← mul_assoc G, ← mul_assoc G, v579514 a, one_mul, ← mul_assoc,
    ← mul_assoc, c]
theorem w736778 {D : w063846} {x : w295602 D.n ℂ} (h : w098575 x) (i j : Fin D.n) : ad D.L ℂ x i j ∈ (⊥ : Subring ℂ) := by
  simp only [w581521.ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul]
  exact sum_mem fun k _ => mul_mem (h k) (intCast_mem _ _)

theorem w382262 {K : ℕ} {κ : Type} {Λ : (Fin K → ℂ) →ₗ[ℂ] w300491 (g + r)} {Z : (Fin K → ℂ) →ₗ[ℂ] w295602 B.E.n ℂ} {A : (Fin K → ℂ) →ₗ[ℂ] κ → ℂ}
    (z : (∀ ζ, w098575 ζ → ∀ a b, Λ ζ a b ∈ (⊥ : Subring ℂ)) ∧ w422311 Z ∧ w422311 A) {c : ℝ} (hc : 0 ≤ c) : ∃ c' : ℝ, 1 ≤ c' ∧
    ∀ (l : B.L r) Y v, 1 ≤ Y → w704127 l Y v → ∃ A' : (Fin K → ℂ) →ₗ[ℂ] ((w613553 (g + r) × w613553 (g + r)) ⊕ w228282.v297605 B.E.n) ⊕ κ → ℂ, w422311 A' ∧
      (∀ s, A' s = 0 → w732858 (Λ s) ∈ w228282.v015092 l.1 ∧ Commute (w951490 fun e => (v e : ℂ)) (ad B.E.L ℂ (Z s)) ∧ A s = 0) ∧
      ∀ ζ, ∀ W ∈ w228282.v015092 l.1, ∀ w, (∀ i j, ‖w732858 (Λ ζ) i j - W i j‖ ≤ c) → Commute (w951490 fun e => (v e : ℂ)) (ad B.E.L ℂ w) →
        ‖Z ζ + w‖ ≤ c → (∀ k, ‖A ζ k‖ ≤ c) → ∀ k, ‖A' ζ k‖ ≤ c' * Y := by
  obtain ⟨b, w277002, hb⟩ := w082629.w246440 (D := B.E)
  obtain ⟨m, m0, hm⟩ : ∃ m : ℝ, 0 ≤ m ∧ m = (g + r : ℕ) + (g + r : ℕ) := ⟨_, by positivity, rfl⟩
  have p1 : 0 ≤ m * m * c := by positivity
  have p2 : 0 ≤ b * c := by positivity
  refine ⟨m * m * c + b * c + c + 1, by linarith, fun l Y v y h => ?_⟩
  obtain ⟨L, l1, w079641⟩ := h.du
  have w844658 : ‖(fun i j => (v (.inr (i, j)) : ℂ) : w523590 B.E.n)‖ ≤ Y := (pi_norm_le_iff_of_nonneg (by linarith)).2 fun i =>
    (pi_norm_le_iff_of_nonneg (by linarith)).2 fun j => (Complex.norm_intCast _).trans_le (h.w236842 _)
  replace hb : ∀ w i j, ‖(ad B.E.L ℂ w * (w951490 fun e => (v e : ℂ)) - (w951490 fun e => (v e : ℂ)) * ad B.E.L ℂ w) i j‖ ≤ _ := fun w => hb w _
  have w486047 : ∀ i j, (w951490 fun e => (v e : ℂ)) i j ∈ (⊥ : Subring ℂ) := fun _ _ => intCast_mem _ _
  generalize (w951490 fun e => (v e : ℂ)) = V at *
  refine ⟨w184513 (w184513 (LinearMap.pi fun k => traceLinearMap _ ℂ ℂ ∘ₗ LinearMap.mulLeft ℂ (w228282.toC (v886128 (L k))) ∘ₗ w732858 ∘ₗ Λ)
    (w764599 ∘ₗ (LinearMap.mulRight ℂ V - LinearMap.mulLeft ℂ V) ∘ₗ w747705.w447472 B.E.L ℂ ∘ₗ Z)) A, fun ζ u => ?_, fun s u =>
      ⟨(w079641 _).2 fun k => congrFun u (.inl (.inl k)), (sub_eq_zero.1 (Matrix.ext fun i j => congrFun u (.inl (.inr (i, j))))).symm,
        funext fun k => congrFun u (.inr k)⟩, fun ζ W w247127 w w187560 w850106 w392929 w705478 => ?_⟩
  · rintro ((k | ⟨i, j⟩) | k)
    · exact (w228282.N.w877365 (L k) (Λ ζ)).subst (motive := (· ∈ (⊥ : Subring ℂ)))
        (sum_mem fun e _ => mul_mem (intCast_mem _ _) (z.1 ζ u _ _))
    · exact sub_mem (sum_mem (t := Finset.univ) fun e _ => mul_mem (w736778 (z.2.1 ζ u) i e) (w486047 e j))
        (sum_mem (t := Finset.univ) fun e _ => mul_mem (w486047 i e) (w736778 (z.2.1 ζ u) e j))
    · exact z.2.2 ζ u k
  · rintro ((k | ⟨i, j⟩) | k)
    · have := w228282.N.w345936 (Y := w732858 (Λ ζ) - W) (l1 k) w187560
      rw [Matrix.mul_sub, trace_sub, (w079641 W).1 w247127 k, sub_zero, ← hm] at this
      exact this.trans (by nlinarith)
    · have := (hb (Z ζ + w) i j).trans (mul_le_mul (mul_le_mul_of_nonneg_left w392929 w277002) w844658 (norm_nonneg _) p2)
      rw [w747705.w512220, add_mul, mul_add, w850106.eq, add_sub_add_right_eq_sub] at this
      exact this.trans (by nlinarith)
    · exact (w705478 k).trans (by nlinarith)

section
variable {K : ℕ} {κ : Type} {X : (Fin K → ℂ) → B.P r} {Λ z₀ G Z} {A : (Fin K → ℂ) →ₗ[ℂ] κ → ℂ} {w915899 𝔉 c F}
  (h : w631781 Θ X Λ z₀ G Z A w915899 𝔉 c F) (μ : ℕ × ℕ)
def w007812 (_ : w631781 Θ X Λ z₀ G Z A w915899 𝔉 c F) (μ : ℕ × ℕ) (d : w529675 B r → ℂ) (ζ : Fin K → ℂ) : Prop :=
  (w879198 μ d (Λ ζ) ∧ B.E.w746031 (v674267 (G ζ) * w951490 d * G ζ) z₀) ∧ w915899 ζ
theorem w932542 (a : w481439) : v499387 (w657071 (w529675 B r ⊕ Fin K)) fun x => w007812 h μ (fun e => x (.inl e)) fun j => x (.inr j) := by
  obtain ⟨L, _, R, hR⟩ := w228282.N.v319415 a.k (g + r) μ.1 μ.2 (w613553 (g + r) × w613553 (g + r))
  have p : w863079 (w657071 (w529675 B r ⊕ Fin K)) fun x j => x (.inr j) := fun j => w710725 (Sum.inr j)
  obtain ⟨p1, p2⟩ := h.pm _ _ p
  have w042049 : w508730 (w657071 (w529675 B r ⊕ Fin K)) fun x => w951490 fun e => x (.inl e) := fun i j => w710725 (Sum.inl (Sum.inr (i, j)))
  have w182631 : w863079 (w657071 (w529675 B r ⊕ Fin K)) fun x => Sum.elim (fun e => x (.inl (.inl e))) (w228282.v676901 (Λ fun j => x (.inr j))) := by
    rintro (e | e)
    exacts [w710725 (Sum.inl (Sum.inl e)), w059053 p (w764599 ∘ₗ Λ) e]
  have w682313 : v499387 (w657071 (w529675 B r ⊕ Fin K)) fun x => w879198 μ (fun e => x (.inl e)) (Λ fun j => x (.inr j)) :=
    ⟨L, inferInstance, fun x l => eval (Sum.elim (fun e => x (.inl (.inl e))) (w228282.v676901 (Λ fun j => x (.inr j)))) (R l),
      fun l => w601988 w182631 (R l), fun x => (hR _ _).1.symm⟩
  exact (w682313.v873474 (w716311 (((w032408 p1).mul w042049).mul p1) z₀)).v873474 p2
variable {μ}
theorem w422927 (b : w037870) {ζ d} (t : w165337 B.E (G ζ) z₀ (B.v687841 (X ζ))) : w007812 h μ d ζ ↔ w287700 μ d (X ζ) ∧ w915899 ζ := by
  rw [w007812, w287700, h.fst, (((b.aut _).2.2 _ h.mem).2.2.2 _ _ (h.aut ζ) t).2.2, inv_eq_right_inv (v579514 (h.aut ζ))]
theorem w413424 (a : w481439) {l : B.L r} {Y v p} (w573381 : w704127 l Y v) (hp : w668408 l p) {ζ t} (e1 : w732858 (Λ t) ∈ w228282.v015092 l.1)
    (e2 : Commute (w951490 fun e => (v e : ℂ)) (ad B.E.L ℂ (Z t))) (w694113 : A t = 0) (u : w007812 h μ (fun e => v e) ζ) :
    w007812 h μ (fun e => v e) (ζ + t) := by
  obtain ⟨w033666, w574061⟩ := ((a.l.w098096 g r).1 _ _ hp.1).2.1 (Λ ζ) (Λ t) e1
  rw [w007812, w261230 (h.aut ζ) (h.aut _) (h.add ζ t w694113).1
    (((Commute.one_right _).add_right e2).add_right ((e2.pow_right 2).smul_right _)).eq.symm, w879198, w573381.sp, map_add, w033666, w574061, ← w573381.sp]
  exact ⟨u.1, (h.add ζ t w694113).2 u.2⟩
theorem v163401 (b : w037870) {l : B.L r} {Y v p'} (w573381 : w704127 l Y v) (hp' : w668408 l p') (f : w387038 α β δ) {p} (hp : p ∈ 𝔉)
    (k : w810138.v028199.Germ (fun d ζ => (∀ k, eval (F (w745872 ζ)) (f.1 k) = 0) ∧ w007812 h (w965329 l p') d ζ) v p) : v949032 Θ f (X p) l := by
  obtain ⟨d, ζ, h1, h2, rfl, h4, h5, w911673, h7⟩ := k
  choose H H0 hH using h7
  obtain ⟨w747348, w583709⟩ := h.w754461 ζ h2 hp
  obtain ⟨ρ, r1, r2⟩ := w082629.w808087 (w747348.eventually_analyticAt.and (h1.eventually_analyticAt.and (w583709.and
    (w911673.and (eventually_all.2 fun e => eventually_all.2 (hH e))))))
  have o := w082629.w499379 (f := fun s => v811181 (X (ζ s))) fun t ht => (r1 t ht).1
  refine ⟨Y, v, p', fun t => X (ζ (ρ * t)), fun t => d (ρ * t), w573381, hp', ⟨⟨fun i => o (.inl i), fun t ht => (r1 t ht).2.2.1.1.1⟩,
      fun i => o (.inr i), fun t ht => (r1 t ht).2.2.1.1.2, by_contra fun n => h5 (r2 (fun s => ζ s = ζ 0) fun t ht =>
        (r1 t ht).2.2.1.2.2.2 (r1 t ht).2.2.2.1.2.2 (by_contra fun m => n ⟨t, ht, by simpa only [mul_zero] using m⟩))⟩,
    by simp only [mul_zero], w082629.w499379 (f := d) fun t ht => (r1 t ht).2.1, by simp only [mul_zero, h4],
    fun j => ⟨H (j 0) (j 1), H0 _ _, fun t ht => ?_⟩, fun t ht => ⟨(w924737 f (r1 t ht).2.2.1.2.2.1).1 (r1 t ht).2.2.2.1.1,
      ((w422927 h b (r1 t ht).2.2.1.2.1).1 (r1 t ht).2.2.2.1.2).1⟩⟩
  refine (congrArg (eval · _) (funext fun i => ?_)).trans ((r1 t ht).2.2.2.2 (j 0) (j 1))
  fin_cases i <;> rfl
end

theorem w361913 (a : w481439) (b : w037870) [Fintype α] [Fintype β] {𝔊} (h : w121925 Θ 𝔊) {c₁ ε : ℝ} (hc : 0 < c₁) (hε : 0 < ε) (μ : ℕ × ℕ) :
    w830823 ε (w947202 (β := β) (δ := δ) Θ c₁) (v949032 Θ) {q | q.1 ∈ 𝔊 ∧ w965329 q.2 q.1 = μ} := by
  classical
  obtain ⟨K, κ, _, X, Λ, z₀, G, Z, A, w915899, 𝔉, c, F, h, s⟩ := h
  obtain ⟨C₁, w962180⟩ := (a.l.w098096 g r).2 c₁ hc
  obtain ⟨C, hC⟩ := w295311 a.G.w361268 δ (((w613553 (g + r) × w613553 (g + r)) ⊕ w228282.v297605 B.E.n) ⊕ κ) β (fun ζ m => (h.box ζ m).1) h.w464246
    (w932542 h μ a) hε
  obtain ⟨x₁, x1⟩ := Finite.exists_le fun e : Fin K × w613553 (g + r) × w613553 (g + r) => ‖w732858 (Λ (Pi.single e.1 1)) e.2.1 e.2.2 - 0‖
  obtain ⟨x₂, w838305⟩ := Finite.exists_le fun j : Fin K => ‖Z (Pi.single j 1) + 0‖
  obtain ⟨x₃, w862646⟩ := Finite.exists_le fun e : Fin K × κ => ‖A (Pi.single e.1 1) e.2‖
  obtain ⟨c₂, c0⟩ := Finite.exists_le ![0, c, C₁, x₁, x₂, x₃]
  obtain ⟨c', w905775, w590779⟩ := w382262 h.int (c0 0)
  refine ⟨C * c' ^ ε, fun f Y S l y hS hcard => ?_⟩
  obtain ⟨S', hS', rfl⟩ := (Finset.subset_set_image_iff (s := 𝔉) (f := X)).1 fun p hp => s (hS p hp).1.1
  replace hS := fun ζ (m : ζ ∈ S') => hS _ (Finset.mem_image_of_mem _ m)
  have rk : ∀ ζ ∈ S', w965329 (l (X ζ)) (X ζ) = μ := fun ζ m => (hS ζ m).1.2
  choose! v w573381 using fun ζ m => (hS ζ m).2.2.2.2
  have y' : Y ≤ c' * Y := le_mul_of_one_le_left (by linarith) w905775
  have w156992 := fun ζ (m : ζ ∈ S') => (h.w754461 (fun _ => ζ) analyticAt_const (hS' m)).2.self_of_nhds
  have ad : ∀ p' ∈ S', ∀ p ∈ S', w287700 μ (fun e => v p' e) (X p) ↔ w668408 (l (X p')) (X p) := fun p' m' p m => by
    rw [← rk p' m']
    exact w938328 a b (w573381 p' m') (hS p' m').2.2.2.1 (w156992 p m).1
  obtain ⟨p, hp, p', hp', k⟩ := hC (c' * Y) S' v f.1 (y.trans y')
    (fun k => (f.2 k).elim fun e u => u.2.totalDegree_le.trans u.1)
    (fun p m => ⟨hS' m, (w924737 f (w156992 p m).2.2.1).2 (hS p m).2.1, (w422927 h b (w156992 p m).2.1).2 ⟨(ad p m p m).2 (hS p m).2.2.2.1,
      (h.box p (hS' m)).2.2.2⟩, fun e => ((w573381 p m).w236842 e).trans y'⟩)
    (fun p' m' => by
      obtain ⟨A', a1, a2, a3⟩ := w590779 _ Y _ y (w573381 p' m')
      refine ⟨A', a1, fun j => a3 _ 0 (zero_mem _) 0 (fun i i' => (x1 (j, i, i')).trans (c0 3))
        (by rw [w747705.w128633]; exact Commute.zero_right _) ((w838305 j).trans (c0 4)) fun k => (w862646 (j, k)).trans (c0 5),
        fun t ζ e => w413424 h a (w573381 p' m') (hS p' m').2.2.2.1 (a2 t e).1 (a2 t e).2.1 (a2 t e).2.2, fun p m u => ?_⟩
      have u1 := ((w422927 h b (w156992 p m).2.1).1 u).1
      obtain ⟨W, w247127, w187560⟩ := w962180 _ _ (hS p m).2.2.1 ((ad p' m' p m).1 u1).1
      obtain ⟨-, w747348, w583709, -⟩ := h.box p (hS' m)
      rw [h.fst] at w187560
      refine a3 p W w247127 _ (fun i j => (w187560 i j).trans (c0 2)) ?_ (w583709.trans (c0 1)) fun k => (w747348 k).trans (c0 1)
      rw [w747705.w758509]
      exact Commute.smul_right (w082629.v888293 b.aut (w105584 (w156992 p m).1) (v := w951490 (v p')) u1.2) _)
    (by
      rw [Real.mul_rpow (by linarith) (by linarith), ← mul_assoc]
      exact hcard.trans_le (Nat.cast_le.2 Finset.card_image_le))
  rw [← rk p' hp'] at k
  exact ⟨_, Finset.mem_image_of_mem _ hp, _, Finset.mem_image_of_mem _ hp', v163401 h b (w573381 p' hp') (hS p' hp').2.2.2.1 f (hS' hp) k⟩
end w175273.N
