import P.M99085
import P.M59887

set_option autoImplicit false
noncomputable section
namespace w581521.v405338
open Matrix Set w581521.v568754 w581521.w234091 w581521.w234091.w544874 MvPolynomial
open v805736.w446365 (w844588 w253824)
open w810138.F (w357546 v383889)

section
variable {A κ : Type} {X : Set A} {θ : A → κ → ℂ} {𝓕 : Set (A → ℂ)} {c c' δ : ℕ} {V V' : Set A}
theorem w133511.mono (h : w133511 θ c V) (l : V' ⊆ V) : w133511 θ c V' := fun S a => h S (a.trans l)
theorem w133511.le (h : w133511 θ c V) (l : c ≤ c') : w133511 θ c' V := fun S a b => (h S a b).trans l
theorem w030853 (h : ∀ p ∈ V, w133511 θ c V) : w133511 θ c V := fun S a =>
  S.eq_empty_or_nonempty.elim (fun z _ => by simp [z]) fun ⟨p, u⟩ => h p (a u) S a
theorem w133511.v005054 (h : w133511 θ c V) (h' : w133511 θ c' V') : w133511 θ (c + c') (V ∪ V') := fun S a b => by
  classical
  rw [← Finset.card_filter_add_card_filter_not (s := S) (· ∈ V)]
  have k := fun (P : A → Prop) p (u : p ∈ S.filter P) q (w : q ∈ S.filter P) => b p (Finset.mem_filter.1 u).1 q (Finset.mem_filter.1 w).1
  exact add_le_add (h _ (fun _ u => (Finset.mem_filter.1 u).2) (k _))
    (h' _ (fun _ u => (a (Finset.mem_filter.1 u).1).resolve_left (Finset.mem_filter.1 u).2) (by convert k fun p => p ∉ V))
theorem w717044 (n1 : w810138.F.w966260) (n : w810138.F.w937705 X 𝓕) {T : Set A → Prop} (t0 : T ∅) (t1 : ∀ Y Z W, T Y → T Z → W ⊆ Y ∪ Z → T W)
    (v : w810138.F.v556251 X 𝓕 V) (h : ¬ T V) :
    ∃ W ⊆ V, w810138.F.w989219 X 𝓕 W ∧ ∀ W', w810138.F.v556251 X 𝓕 W' → ¬ W ⊆ W' → ¬ T (W \ W') := by
  obtain ⟨W, ⟨a, b, c⟩, m⟩ := n.wf {W | w810138.F.v556251 X 𝓕 W ∧ W ⊆ V ∧ ¬ T W} ⟨V, v, subset_rfl, h⟩ fun _ u => u.1
  have k : ∀ Y, w810138.F.v556251 X 𝓕 Y → ¬ W ⊆ Y → T (W ∩ Y) := fun Y y z => by_contra fun t =>
    z ((m ⟨(n1 _ _ _ n).1 W Y a y, inter_subset_left.trans b, t⟩ inter_subset_left).trans inter_subset_right)
  exact ⟨W, b, ⟨a, nonempty_iff_ne_empty.2 fun z => c (z ▸ t0), fun Y Z y z l => by_contra fun t => c (t1 _ _ _
    (k Y y (not_or.1 t).1) (k Z z (not_or.1 t).2) fun p u => (l u).imp (And.intro u) (And.intro u))⟩,
    fun Y y z t => c (t1 _ _ _ (k Y y z) t (inter_union_diff W Y).ge)⟩
variable (θ δ) in
def v593690 {r : ℕ} (y : Fin r → A) : Prop :=
  ∀ P : Fin r → MvPolynomial κ ℂ, (∀ i, (P i).IsHomogeneous δ) → (of fun i l => eval (θ (y l)) (P i)).det = 0
theorem v954721 [Fintype κ] (δ : ℕ) : ∃ μ : ℕ, ∀ V, v468098 X θ δ V → ∃ r ≤ μ, ∃ y : Fin r → A, (∀ l, y l ∈ X) ∧
    V = {p ∈ X | v593690 θ δ (Fin.cons p y : Fin (r + 1) → A)} := by
  refine ⟨Module.finrank ℂ (restrictTotalDegree κ ℂ δ), fun V ⟨T, t, e⟩ => ?_⟩
  have w236842 : Module.finrank ℂ (restrictTotalDegree κ ℂ δ) ∈ upperBounds {r | ∃ y : Fin r → A, (∀ l, y l ∈ V) ∧ ¬ v593690 θ δ y} := by
    rintro r ⟨y, -, d⟩
    obtain ⟨P, d⟩ := not_forall.1 d
    obtain ⟨p, d⟩ := Classical.not_imp.1 d
    simpa using (LinearIndependent.of_comp (v := fun i => (⟨P i, (mem_restrictTotalDegree _ _ _).2 (p i).totalDegree_le⟩ :
      restrictTotalDegree κ ℂ δ)) ((LinearMap.pi fun l => (aeval (θ (y l))).toLinearMap).comp (Submodule.subtype _))
      (linearIndependent_rows_of_det_ne_zero d)).fintype_card_le_finrank
  have m := Nat.sSup_mem (s := {r | ∃ y : Fin r → A, (∀ l, y l ∈ V) ∧ ¬ v593690 θ δ y}) ⟨0, Fin.elim0, nofun, fun d => one_ne_zero (det_fin_zero.symm.trans (d Fin.elim0 nofun))⟩ ⟨_, w236842⟩
  obtain ⟨y, a, d⟩ := id m
  refine ⟨_, w236842 m, y, fun l => (e.le (a l)).1, Subset.antisymm (fun p u => ⟨(e.le u).1, by_contra fun z =>
    (Nat.lt_succ_self _).not_ge (le_csSup ⟨_, w236842⟩ ⟨_, Fin.cases u a, z⟩)⟩) fun p u => e.ge ⟨u.1, fun Q q => by_contra fun z =>
      d fun P w => ?_⟩⟩
  have := u.2 (Fin.cons Q P) (Fin.cases (t Q q) w)
  rw [det_succ_row_zero, Fin.sum_univ_succ, Finset.sum_eq_zero fun l _ => by simp [(e.le (a l)).2 Q q], add_zero] at this
  exact (mul_eq_zero.1 this).resolve_left (by simpa using z)
end

variable {D D' E : w063846} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} {κ : Type} [Fintype κ] {θ : w295602 D'.n ℝ → κ → ℂ} {𝒯 : Finset (Finset κ)}
  {𝓕 : Set (w295602 D.n ℝ → ℂ)} {𝓖 : Set (w295602 E.n ℝ → ℂ)} {δ r : ℕ}
structure w799124 (D D' : w063846) (π : w295602 D.n ℝ → w295602 D'.n ℝ) : Prop where
  mem : ∀ x ∈ D.X, π x ∈ D'.X
  w457948 : ∀ f ∈ D'.w414667, (fun x => f (π x)) ∈ D.w414667
  eqv : ∀ γ ∈ D.w499190 3, ∃ β ∈ D'.w499190 3, ∀ x, π (v089970 γ x) = v089970 β (π x)
theorem w799124.comp {π ρ} (a : w799124 D D' π) (b : w799124 E D ρ) : w799124 E D' fun z => π (ρ z) :=
  ⟨fun z u => a.mem _ (b.mem z u), fun f u => b.w457948 _ (a.w457948 f u), fun γ u =>
    let ⟨β, w, k⟩ := b.eqv γ u; (a.eqv β w).imp fun _ t => ⟨t.1, fun z => (congrArg π (k z)).trans (t.2 _)⟩⟩
variable (v : w579524)
include v
theorem v675756 (h : w028215 e) : w799124 E D (fun z i => z (e (.inl i))) ∧ w799124 E D' fun z i => z (e (.inr i)) := by
  refine ⟨⟨fun z u => ?_, fun _ => w397338 h v.ch, fun γ u => ?_⟩, fun z u => ?_, fun _ => w971959 h v.ch, fun γ u => ?_⟩
  · obtain ⟨x, y, rfl⟩ := w133794 e z
    exact (w243096 x y).symm ▸ ((w719340 h x y).1 u).1
  · obtain ⟨α, a, β, -, rfl⟩ := (w533209 h v γ).1 u
    exact ⟨α, a, fun z => by obtain ⟨x, y, rfl⟩ := w133794 e z; rw [w055416, w243096, w243096]⟩
  · obtain ⟨x, y, rfl⟩ := w133794 e z
    exact (w878830 x y).symm ▸ ((w719340 h x y).1 u).2
  · obtain ⟨α, -, β, a, rfl⟩ := (w533209 h v γ).1 u
    exact ⟨β, a, fun z => by obtain ⟨x, y, rfl⟩ := w133794 e z; rw [w055416, w878830, w878830]⟩
theorem w857491 (D' : w063846) (r : ℕ) : ∃ (D : w063846) (π : Fin r → w295602 D.n ℝ → w295602 D'.n ℝ), (∀ l, w799124 D D' (π l)) ∧
    ∀ y : Fin r → w295602 D'.n ℝ, (∀ l, y l ∈ D'.X) → ∃ x ∈ D.X, (fun l => π l x) = y := by
  induction r with
  | zero => exact ⟨D', Fin.elim0, nofun, fun _ _ => ⟨_, v929462 D', funext nofun⟩⟩
  | succ r ih =>
    obtain ⟨D, π, a, b⟩ := ih
    obtain ⟨E, e, h⟩ := v592540 D D'
    refine ⟨E, Fin.cons (fun z i => z (e (.inr i))) fun l z => π l fun i => z (e (.inl i)),
      Fin.cases (v675756 v h).2 fun l => (a l).comp (v675756 v h).1, fun y u => ?_⟩
    obtain ⟨x, w, k⟩ := b (fun l => y l.succ) fun l => u _
    exact ⟨_, (w719340 h x _).2 ⟨w, u 0⟩, funext (Fin.cases (w878830 _ _) fun l => (congrArg (π l) (w243096 _ _)).trans (congrFun k l))⟩
variable (B : D'.Base 3 θ 𝒯) (a : v080436 D (D.w499190 3) 𝓕)
include B a
theorem w069277 {π : Fin r → w295602 D.n ℝ → w295602 D'.n ℝ} (p : ∀ l, w799124 D D' (π l)) :
    w810138.F.v556251 D.X 𝓕 {x ∈ D.X | v593690 θ δ fun l => π l x} := by
  refine (a.cl _).2 ⟨w844588.2 ⟨fun _ u => u.1, fun x u n => ?_⟩, w341202.2 fun γ g x u => ⟨w893910 v.lv g u.1, fun P w => ?_⟩⟩
  · obtain ⟨P, d⟩ := not_forall.1 fun z => n ⟨u, z⟩
    obtain ⟨w, d⟩ := Classical.not_imp.1 d
    refine ⟨fun x => (of fun i l => eval (θ (π l x)) (P i)).det, ?_, d, fun y t => t.2 P w⟩
    simp only [det_apply', of_apply]
    exact w473002 (R := w457948 D) fun s _ => mul_mem (w605324 _) (w755863 (R := w457948 D) fun l _ => (p l).w457948 _ (w271985 B.w499379 _))
  · choose β b k using fun l => (p l).eqv γ g
    choose s _ t using fun l => (B.sep _ ((p l).mem x u.1) _ (w893910 v.lv (b l) ((p l).mem x u.1))).2 ⟨_, b l, rfl⟩
    simp only [k, t, fun i => w615984 (w i)]
    exact (det_mul_row (fun l => s l ^ δ) _).trans (mul_eq_zero_of_right _ (u.2 P w))
variable (h : w028215 e) (b : v080436 E (E.w499190 3) 𝓖) {Z : Set (w295602 D.n ℝ)} {W : Set (w295602 E.n ℝ)} (w : w810138.F.w989219 E.X 𝓖 W)
include h b w
theorem w255853 (fb : w811979) (z : w810138.F.w989219 D.X 𝓕 Z) (l : ∀ x y, w426023 e x y ∈ W → x ∈ Z) :
    ∃ (m c : ℕ) (W' : Set (w295602 E.n ℝ)), w810138.F.v556251 E.X 𝓖 W' ∧ ¬ W ⊆ W' ∧ w810138.F.dim E.X 𝓖 W ≤ w810138.F.dim D.X 𝓕 Z + m ∧
      (∀ x y, w426023 e x y ∈ W \ W' → ∃ F, w810138.F.w989219 D'.X (w357546 θ) F ∧ y ∈ F ∧ (∀ t ∈ F, w426023 e x t ∈ W) ∧
        m ≤ w810138.F.dim D'.X (w357546 θ) F) ∧ (m = 0 → ∀ x, w133511 θ c {y | w426023 e x y ∈ W \ W'}) := by
  obtain ⟨_, η, 𝒰, B'⟩ := v.w925231 D 3 three_pos dvd_rfl
  have e1 := a.e.symm.trans (w043570 v B').e
  have e2 := b.e.symm.trans (b.congr fun W => (v.w824638 D D' E e h 3 _ _ η 𝒰 θ 𝒯 three_pos dvd_rfl B' B W).symm).e
  unfold w810138.F.w989219 at z w
  unfold w810138.F.dim w810138.F.v043199 w810138.F.w989219
  rw [e1] at z ⊢
  rw [e2] at w ⊢
  exact fb _ _ _ _ _ _ _ _ (w426023 e) η θ _ 𝒰 𝒯 B'.model B.model (w133794 e) (fun x y => ⟨w719340 h x y, w771944 η θ⟩) Z W z w l
theorem w411932 {x y F V} (d : ∀ Y, w810138.F.v556251 D.X 𝓕 Y → (∀ x y, w426023 e x y ∈ W → x ∈ Y) → Z ⊆ Y)
    (f : w810138.F.w989219 D'.X (w357546 θ) F) (u : y ∈ F) (l : F ⊆ v276258 e x W) (l' : F ⊆ V) (m : 1 ≤ w810138.F.dim D'.X (w357546 θ) F)
    (m' : w810138.F.dim E.X 𝓖 W ≤ w810138.F.dim D.X 𝓕 Z + w810138.F.dim D'.X (w357546 θ) F) (j : ¬ v383889 D'.X θ D'.w245002 V y) :
    E.sd (w426023 e x y) + w810138.F.w316019 D.X 𝓕 D.w060384 Z < D.sd x + w810138.F.w316019 E.X 𝓖 E.w060384 W := by
  have a' := w043570 v B
  obtain ⟨T, t⟩ := (b.snd v).2 W w
  obtain ⟨G, g, rfl, k⟩ := v233583 h v (w533209 h v) a' b t.1.1 f (fun _ s => t.1.2 (l s)) u
  have i := a.w384715 _ _ (L.w115923 (w546915 h g))
  have w456038 := w199134 (X := D.X) (𝓕 := 𝓕) (w877735 (w546915 h g)) (d _ i.1.1 fun p q s => by
    obtain ⟨γ, c, z, o, s⟩ := t.1.2 s
    obtain ⟨α, c', β, -, rfl⟩ := (w533209 h v γ).1 c
    obtain ⟨p', q', rfl⟩ := w133794 e z
    rw [w055416] at s
    exact ⟨α, c', p', ⟨((w719340 h _ _).1 o.1).1, w170043.2 ⟨_, (congrArg (· ∈ w398963 G) (w155990 _ _ _ _)).mp o.2⟩⟩, ((w584070 _ _ _ _).1 s).1⟩)
  have n := (w697107 h g).1
  obtain ⟨w475049, w303567⟩ := (v.w811016 D' _ y).2 n
  have w824431 := (v.w924829 D' _ y (L.w733777 n (L.w115923 (L.w958473 n.1)))).2.2.2.2.2.2.1
  rw [w063846.slice, L.w227722, inf_inf_distrib_right] at w824431
  rw [w063846.slice, w063846.slice, w824431] at w303567
  have w353047 := w556610 h g
  have o : ∀ p ∈ F, w810138.F.dim D'.X (w357546 θ) (D'.w245002 p) = D'.sd p := fun p s =>
    (a'.w384715 _ p (L.w115923 (L.w958473 (w253824 f.1 s)))).2
  have w629055 : ¬ D'.w457948 (w595371 e G ⊔ D'.v804134 y) y ≤ D'.sd y + w810138.F.dim D'.X (w357546 θ) F := fun z => j ⟨F, f, u, l', m, fun p s => by
    rw [o p s, o y u]
    exact ((a'.w788870 v (w877735 w475049) (w253176 (fun _ c => And.intro c.1 (L.w156905.2 le_sup_left c.2)) (k s))).trans
      (a'.w384715 _ _ (L.w115923 w475049)).2.le).trans z⟩
  rw [w873941 v.n1 b.n t, (b.w384715 _ _ (L.w115923 g)).2, w900787 h g]
  rw [i.2] at w456038
  change w810138.F.w316019 D.X 𝓕 D.w060384 Z ≤ _ at w456038
  omega

end w581521.v405338
