import P.M23627
import P.M60826
import P.M99357
import P.M06319

set_option autoImplicit false
noncomputable section
namespace w581521.G
open Matrix MvPolynomial Filter Topology Set w581521.v783488 w581521.v286093
open w810138.F (w357546 v343061 w255389 v246913)
open w174642.w484517 (w964983)

theorem hom {κ : Type} {P : MvPolynomial κ ℂ} {k : ℕ} (h : P.IsHomogeneous k) (s : ℂ) (x : κ → ℂ) :
    eval (s • x) P = s ^ k * eval x P := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d u => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    ← h.degree_eq_sum_deg_support u]
  ring
theorem w489201 {A κ : Type} (θ : A → κ → ℂ) (c₀ : κ) (y : A) : v343061 θ c₀ y = (θ y c₀)⁻¹ • θ y :=
  funext fun _ => div_eq_inv_mul _ _
theorem w744084 {n m : ℕ} (H : w427199 n ℂ) (l : Option (Fin m) × Option (Fin m) → w427199 n ℂ) (η : Fin m → ℂ) :
    w914363 (fun a => H * l a) η = H * w914363 l η := by simp only [w914363, Finset.mul_sum, mul_smul_comm]

abbrev w421579 (κ : Type) (n m : ℕ) := (Option κ ⊕ (Option (Fin m) × Option (Fin m)) × Fin n × Fin n) ⊕ Fin m ⊕ Fin n × Fin n
def w277309 {κ R : Type} [CommRing R] {n m : ℕ} (z : w421579 κ n m → R) : w427199 n R :=
  ∑ a : Option (Fin m) × Option (Fin m), ((a.1.elim 1 fun i => z (.inr (.inl i))) * a.2.elim 1 fun i => z (.inr (.inl i))) •
    of fun p q => z (.inl (.inr (a, p, q)))
def w091238 {κ : Type} {n : ℕ} (m : ℕ) (I : Ideal (MvPolynomial κ ℂ)) (π : w427199 n ℂ) : Set (w421579 κ n m → ℂ) :=
  {z | z ∘ Sum.inl ∘ Sum.inl ∘ some ∈ zeroLocus ℂ I ∧ (1 - π) * w277309 z = 0 ∧ w277309 z * (of fun p q => z (.inr (.inr (p, q)))) = π}
theorem w678892 {κ : Type} {n : ℕ} (m : ℕ) (I : Ideal (MvPolynomial κ ℂ)) (π : w427199 n ℂ) :
    ∃ 𝓔 : Set (MvPolynomial (w421579 κ n m) ℂ), ∀ z, (∀ f ∈ 𝓔, eval z f = 0) ↔ z ∈ w091238 m I π := by
  refine ⟨rename (Sum.inl ∘ Sum.inl ∘ some) '' I ∪ ((range fun p : Fin n × Fin n => ((1 - π).map C * w277309 X : w427199 n (MvPolynomial (w421579 κ n m) ℂ)) p.1 p.2) ∪
    range fun p : Fin n × Fin n => (w277309 X * (of fun p q => X (.inr (.inr (p, q)))) - π.map C : w427199 n (MvPolynomial (w421579 κ n m) ℂ)) p.1 p.2), fun z => ?_⟩
  have e : ∀ p q, eval z (w277309 X p q) = w277309 z p q := fun p q => by
    simp only [w277309, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul, of_apply, eval_X]
    exact Finset.sum_congr rfl fun ⟨a, a'⟩ _ => by cases a <;> cases a' <;> simp
  simp only [mem_union, or_imp, forall_and, forall_mem_image, forall_mem_range, Prod.forall, eval_rename, Matrix.sub_apply π,
    Matrix.mul_apply, Matrix.sub_apply (w277309 X * _), map_sub, map_sum, map_mul, e, map_apply, eval_C, of_apply, eval_X, sub_eq_zero]
  exact and_congr Iff.rfl (and_congr Matrix.ext_iff Matrix.ext_iff)

theorem w130823 {σ τ : Type} (x : σ → ℂ) (y : τ → ℂ) (f : MvPolynomial σ ℂ) : eval (Sum.elim x y) (rename Sum.inl f) = eval x f :=
  eval_rename _ _ _
theorem w300128 {σ τ : Type} (x : σ → ℂ) (y : τ → ℂ) (f : MvPolynomial τ ℂ) : eval (Sum.elim x y) (rename Sum.inr f) = eval y f :=
  eval_rename _ _ _
def w353116 {κ ν : Type} {n : ℕ} (x : κ → ℂ) (H : w427199 n ℂ) (l : ν → w427199 n ℂ) : κ ⊕ ν × Fin n × Fin n → ℂ :=
  Sum.elim x fun p => (H * l p.1) p.2.1 p.2.2
theorem w016158 {κ : Type} {n m : ℕ} {I : Ideal (MvPolynomial κ ℂ)} {π H : w427199 n ℂ} {x : Option κ → ℂ} {l}
    {r : Fin m ⊕ Fin n × Fin n → ℂ} : Sum.elim (w353116 x H l) r ∈ w091238 m I π ↔ x ∘ some ∈ zeroLocus ℂ I ∧
      (1 - π) * (H * w914363 l fun i => r (.inl i)) = 0 ∧ (H * w914363 l fun i => r (.inl i)) * (of fun p q => r (.inr (p, q))) = π := by
  rw [← w744084]; rfl
theorem w382937 {n : ℕ} {H π p : w427199 n ℂ} (d : H.det ≠ 0) (w838305 : π * H * p = H * p) (w862646 : p * H⁻¹ * π = H⁻¹ * π) (Q u : w427199 n ℂ) :
    ((1 - π) * (H * Q) = 0 ∧ H * Q * u = π → (1 - p) * Q = 0 ∧ ∃ u, Q * u = p) ∧
      ((1 - p) * Q = 0 ∧ Q * u * p = p → (1 - π) * (H * Q) = 0 ∧ H * Q * (u * H⁻¹ * π) = π) := by
  have cn := fun A : w427199 n ℂ => nonsing_inv_mul_cancel_left H A d.isUnit
  simp only [sub_mul, one_mul, sub_eq_zero]
  refine ⟨fun ⟨w020316, w209388⟩ => ⟨?_, u * (H * p), (cn _).symm.trans ?_⟩, fun ⟨w087246, w105579⟩ => ⟨?_, ?_⟩⟩
  · have e : Q = H⁻¹ * π * (H * Q) := by rw [mul_assoc, ← w020316, cn]
    calc Q = H⁻¹ * π * (H * Q) := e
      _ = p * (H⁻¹ * π * (H * Q)) := by rw [← mul_assoc p, ← mul_assoc p, w862646]
      _ = p * Q := by rw [← e]
  · rw [show H * (Q * (u * (H * p))) = H * Q * u * H * p by simp only [mul_assoc], w209388, w838305, cn]
  · calc H * Q = H * p * Q := by rw [mul_assoc, ← w087246]
      _ = π * H * p * Q := by rw [w838305]
      _ = π * (H * Q) := by rw [mul_assoc, ← w087246, mul_assoc]
  · calc H * Q * (u * H⁻¹ * π) = H * Q * (u * (p * H⁻¹ * π)) := by rw [w862646, mul_assoc u]
      _ = H * (Q * u * p * H⁻¹ * π) := by simp only [mul_assoc]
      _ = π := by rw [w105579, w862646, mul_nonsing_inv_cancel_left _ _ d.isUnit]

theorem w799364 {ι κ μ : Type} (ν : Type) [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] {n : ℕ} {Ω : Set (ι → ℂ)}
    {x : (ι → ℂ) → κ → ℂ} {H : (ι → ℂ) → w427199 n ℂ} {w946805 : μ → (ι → ℂ) → ι → ℂ} {a : μ → κ → MvPolynomial κ ℂ}
    {B : μ → w427199 n (MvPolynomial κ ℂ)} (op : IsOpen Ω)
    (on : ∀ z, (∀ f, (∀ v ∈ Ω, eval (x v) f = 0) → eval z f = 0) → ∃ v ∈ Ω, x v = z)
    (g : ∀ v ∈ Ω, (∀ o, AnalyticAt ℂ (fun v => x v o) v) ∧ (H v).det ≠ 0 ∧ (∀ p q, AnalyticAt ℂ (fun v => H v p q) v) ∧
      (∀ z, ∃ r : μ → ℂ, z = ∑ k, r k • w946805 k v) ∧ ∀ k, AnalyticAt ℂ (w946805 k) v ∧
        (∀ o, fderiv ℂ (fun v => x v o) v (w946805 k v) = eval (x v) (a k o)) ∧
        ∀ p q, fderiv ℂ (fun v => H v p q) v (w946805 k v) = ((B k).map (eval (x v)) * H v) p q) :
    ∃ a', w502732 Ω (fun (l : ν → w427199 n ℂ) v => w353116 (x v) (H v) l) w946805 a' := by
  have w464246 : ∀ l : ν → w427199 n ℂ, ∀ v ∈ Ω, ∀ i, AnalyticAt ℂ (fun v => w353116 (x v) (H v) l i) v := fun l v u => by
    rintro (o | p)
    exacts [(g v u).1 o, w964983.mul (g v u).2.2.1 (w964983.const _) _ _]
  refine ⟨fun k => Sum.elim (fun o => rename Sum.inl (a k o)) fun p => ∑ r, rename Sum.inl (B k p.2.1 r) * X (.inr (p.1, r, p.2.2)),
    op, ⟨fun l v u => analyticAt_pi_iff.2 (w464246 l v u), fun k v u => ((g v u).2.2.2.2 k).1⟩, fun v u => (g v u).2.2.2.1,
    fun l k v u => ?_, fun z u => ?_⟩
  · obtain ⟨-, -, x1, -, w838305⟩ := g v u
    rw [fderiv_pi fun i => (w464246 l v u i).differentiableAt]
    funext i
    rcases i with o | p
    · exact ((w838305 k).2.1 o).trans (w130823 _ _ _).symm
    · refine (DFunLike.congr_fun (HasFDerivAt.fun_sum (u := Finset.univ) fun r _ =>
        (x1 p.2.1 r).differentiableAt.hasFDerivAt.mul_const (l p.1 r p.2.2)).fderiv (w946805 k v)).trans ?_
      simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, (w838305 k).2.2, Sum.elim_inr,
        map_sum, map_mul, w353116, w130823, eval_X, mul_comm (l p.1 _ _)]
      exact congrFun (congrFun (Matrix.mul_assoc ((B k).map (eval (x v))) (H v) (l p.1)) p.2.1) p.2.2
  · obtain ⟨v, w223984, w501625⟩ := on (z ∘ Sum.inl) fun f y => (eval_rename Sum.inl z f).symm.trans (u (rename Sum.inl f)
      fun l v m => (w130823 _ _ _).trans (y v m))
    refine ⟨fun a => (H v)⁻¹ * of fun p q => z (.inr (a, p, q)), v, w223984, funext ?_⟩
    rintro (o | p)
    exacts [congrFun w501625 o, congrFun (congrFun (mul_nonsing_inv_cancel_left _ _ (g v w223984).2.1.isUnit) _) _]

set_option maxHeartbeats 800000 in
theorem w281695 (w456038 : w810138.F.v575289) (w475049 : w810138.F.v952115) (w595371 : w810138.F.w738794) (n1 : w810138.F.w966260) (t1 : w810138.w240694) : w807955 := by
  intro w999659 w589918 w656176 sec w333150 w043879 rel w729383 as alg lv w599009 D M κ _ θ 𝒯 m0 w894543 bs V hV
  classical
  obtain ⟨c, -⟩ := w589918 D
  obtain ⟨hN, w595371⟩ := w595371 _ _ _ _ _ bs.model
  obtain ⟨w674330, w399631, w514551, w532452, w760360⟩ := n1 _ _ _ hN
  obtain ⟨s0, w511153⟩ := w729383 D M κ θ 𝒯 m0 w894543 bs
  replace alg := alg D M κ θ 𝒯 m0 w894543 bs
  choose 𝓡 mU r1 r2 using rel D M κ θ 𝒯 m0 w894543 bs
  have w986635 : ∀ {Z}, w810138.F.v556251 D.X (w357546 θ) Z → Z ⊆ D.X := fun ⟨_, _, e⟩ _ u => (e.subset u).1
  have w733844 : ∀ {k} {P : MvPolynomial κ ℂ}, P.IsHomogeneous k → w810138.F.v556251 D.X (w357546 θ) {y ∈ D.X | eval (θ y) P = 0} :=
    fun {k P} h => ⟨{fun y => eval (θ y) P}, singleton_subset_iff.2 ⟨k, P, h, fun _ => trivial, rfl⟩, by simp⟩
  have w309973 : ∀ {W S}, IsLeast {S | w930344 D M S ∧ W ⊆ S} S → w810138.F.w316019 D.X (w357546 θ) (w930344 D M) W =
      (w810138.F.dim D.X (w357546 θ) S : ℤ) - w810138.F.dim D.X (w357546 θ) W := fun {W S} h => congrArg (fun k : ℕ => (k : ℤ) - w810138.F.dim D.X (w357546 θ) W)
    (IsLeast.csInf_eq ⟨⟨S, h.1.1, h.1.2, rfl⟩, by rintro _ ⟨T, u, v, rfl⟩; exact w532452 _ _ (h.2 ⟨u, v⟩)⟩)
  have dl : ∀ {W S}, w930344 D M S → W ⊆ S → w810138.F.w316019 D.X (w357546 θ) (w930344 D M) W ≤
      (w810138.F.dim D.X (w357546 θ) S : ℤ) - w810138.F.dim D.X (w357546 θ) W := fun {W S} u v =>
    sub_le_sub_right (Int.ofNat_le.2 (Nat.sInf_le (by exact ⟨S, u, v, rfl⟩))) _
  have w124154 : ∀ {W S}, w810138.F.w989219 D.X (w357546 θ) W → w810138.F.w989219 D.X (w357546 θ) S → W ⊆ S →
      w810138.F.dim D.X (w357546 θ) S ≤ w810138.F.dim D.X (w357546 θ) W → W = S := fun {W S} u v x y =>
    by_contra fun n => ((w760360 W u).2 S v (x.ssubset_of_ne n)).not_ge y
  have : Countable (w508236 D.n) := Function.Surjective.countable (f := fun s : Finset (w295602 D.n ℚ) => Submodule.span ℚ (s : Set (w295602 D.n ℚ)))
    fun U => IsNoetherian.noetherian U
  obtain ⟨en, w841737⟩ := exists_surjective_nat (w508236 D.n)
  by_contra con
  choose W hW using fun n => not_forall.1 fun u => con ⟨en '' Iic n, (finite_Iic n).image en, u⟩
  have op := fun n => (Classical.not_imp.1 (hW n)).1
  choose S hS using fun n => s0.2 _ (op n).1
  suffices ∃ U, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∃ y, D.w496948 U y ∧ S n = w059429 (D.w499190 M) (D.v460018 U y) by
    obtain ⟨U, h⟩ := this
    obtain ⟨k, rfl⟩ := w841737 U
    obtain ⟨n, ⟨y, u, v⟩, x⟩ := (h.and ((eventually_ge_atTop k).filter_mono Nat.hyperfilter_le_atTop)).exists
    exact hW n fun _ => ⟨_, ⟨k, x, rfl⟩, y, u, v ▸ hS n⟩
  generalize hyperfilter ℕ = 𝒰
  clear hW con
  obtain ⟨w, hw⟩ := w596902 𝒰 (fun n => w810138.F.dim D.X (w357546 θ) (W n)) (finite_Iic _) fun n => w532452 _ _ (op n).2.1
  obtain ⟨m, hm⟩ := w596902 𝒰 (fun n => w810138.F.dim D.X (w357546 θ) (S n)) (finite_Iic _) fun n => w532452 _ _ (w986635 (s0.1 _ (hS n).1.1).1)
  rcases w with _ | w
  · refine ⟨⊥, hw.mono fun n u => ?_⟩
    obtain ⟨y, hy⟩ := (op n).1.2.1
    have o := w536226 (w986635 (op n).1.1 hy)
    have e := w124154 (alg ⊥ y o).1 (op n).1 (by
      rintro _ ⟨γ, g1, x, x1, rfl⟩
      obtain rfl : x = y := sub_eq_zero.1 (w211200 LinearMap.id ⊥ (fun a v => by
        rw [(Submodule.mem_bot ℚ).1 v]; exact funext fun _ => Rat.cast_zero) x1.2)
      have w382937 := w688049 (((lv D M).1 γ).1 g1).1 x1.1
      obtain ⟨r, -, e⟩ := (bs.sep x x1.1 _ w382937).2 ⟨γ, g1, rfl⟩
      obtain ⟨T, t1, t2⟩ := (op n).1.1
      refine t2.superset ⟨w382937, fun f v => ?_⟩
      have z := (t2.subset hy).2 f v
      obtain ⟨k, P, p1, -, rfl⟩ := t1 v
      exact (congrArg (eval · P) e).trans ((hom p1 _ _).trans (mul_eq_zero_of_right _ z))) (u.le.trans (Nat.zero_le _))
    exact ⟨y, o, ((hS n).2 ⟨⟨⊥, y, o, rfl⟩, e.superset⟩).antisymm (e.subset.trans (hS n).1.2)⟩
  obtain ⟨Z₁, w617143, w020316⟩ := hN.wf {Z | w810138.F.v556251 D.X (w357546 θ) Z ∧ ∀ᶠ n in (𝒰 : Filter ℕ), W n ⊆ Z}
    ⟨V, hV.1, .of_forall fun n => (op n).2.1⟩ fun _ u => u.1
  obtain ⟨y₁, hy₁⟩ : Z₁.Nonempty := w617143.2.exists.elim fun n u => (op n).1.2.1.mono u
  obtain ⟨c₀, k, h, H, w946805, a, B, g1, g2, w731638, w969539, w120277⟩ := w656176 D M κ θ 𝒯 m0 w894543 bs c y₁ (w986635 w617143.1 hy₁)
  have hh : ∀ᶠ n in (𝒰 : Filter ℕ), ¬ W n ⊆ {y ∈ D.X | eval (θ y) h = 0} := Ultrafilter.eventually_not.2 fun u =>
    g2 (w020316 ⟨w674330 _ _ w617143.1 (w733844 g1), (w617143.2.and u).mono fun _ v => subset_inter v.1 v.2⟩ inter_subset_left hy₁).2.2
  have h0 : ∀ y ∈ D.X, eval (θ y) h ≠ 0 → θ y c₀ ≠ 0 := fun y u v => by
    have := w120277 _ (c.bij.2 y u).1
    rw [(c.bij.2 y u).2.1] at this
    exact (this v).1
  have w955998 : ∀ {Z}, w810138.F.v556251 D.X (w357546 θ) Z → ∀ v ∈ c.Ω, c.pt v ∉ Z → ∀ᶠ v' in 𝓝 v, v' ∈ c.Ω ∧ c.pt v' ∉ Z :=
    fun ⟨T, t1, t2⟩ v u x => by
      obtain ⟨f, f1, f2⟩ : ∃ f ∈ T, f (c.pt v) ≠ 0 := by_contra fun n => x (t2.superset ⟨(c.bij.1 v u).1, fun f y =>
        by_contra fun z => n ⟨f, y, z⟩⟩)
      obtain ⟨k, P, -, -, rfl⟩ := t1 f1
      exact Eventually.and (c.op.1.mem_nhds u) (((w007236 (γ := fun v => θ (c.pt v)) (fun i => w731638 i v u) P).continuousAt.eventually_ne
        f2).mono fun v' y z => y ((t2.subset z).2 _ f1))
  let φ := fun (l : Option (Fin m) × Option (Fin m) → w427199 D.n ℂ) (v : Fin c.N → ℂ) => w353116 (w902835 θ c₀ h (c.pt v)) (H v) l
  obtain ⟨a', F⟩ : ∃ a', w502732 {v ∈ c.Ω | eval (θ (c.pt v)) h ≠ 0} φ w946805 a' := w799364 _ (a := a) (B := B)
    (isOpen_iff_mem_nhds.2 fun v u => (w955998 (w733844 g1) v u.1 fun x => u.2 x.2).mono fun v' x =>
      ⟨x.1, fun y => x.2 ⟨(c.bij.1 _ x.1).1, y⟩⟩) (fun z u => by
      obtain ⟨y, w223984, y2, w501625⟩ := w969539 z fun f x => u f fun v m => x _ (c.bij.1 v m.1).1 m.2
      rw [← (c.bij.2 y w223984).2.1] at y2 w501625
      exact ⟨_, ⟨(c.bij.2 y w223984).1, y2⟩, w501625⟩) fun v u => by
    obtain ⟨x0, x1, w838305, -, -, w862646⟩ := w120277 v u.1 u.2
    have r := fun i => (w731638 i v u.1).div (w731638 c₀ v u.1) x0
    refine ⟨?_, x1, w838305, w862646⟩
    rintro (_ | i)
    · exact (w007236 (γ := fun v => v343061 θ c₀ (c.pt v)) r h).inv (show eval _ h ≠ 0 by
        rw [w489201, hom g1]; exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero x0)) u.2)
    · exact r i
  replace F := F.ext (ρ := Fin m ⊕ Fin D.n × Fin D.n)
  have w105420 : ∃ y ∈ V, θ y c₀ ≠ 0 := hh.exists.elim fun n u => (not_subset.1 u).elim fun y v =>
    ⟨y, (op n).2.1 v.1, h0 y (w986635 (op n).1.1 v.1) fun x => v.2 ⟨w986635 (op n).1.1 v.1, x⟩⟩
  replace w475049 := (w475049 _ _ _ _ _ bs.model).2 c₀
  have w575652 : ∀ y ∈ D.X, θ y c₀ ≠ 0 → v343061 θ c₀ y ∈ zeroLocus ℂ (w255389 θ c₀ V) → y ∈ V := fun y u v x =>
    (w475049.1 V hV w105420).2.1.subset ⟨u, fun Q q k e => (mul_eq_zero.1 ((hom e _ _).symm.trans ((congrArg (eval · Q)
      (w489201 θ c₀ y).symm).trans (x Q q)))).resolve_left (pow_ne_zero _ (inv_ne_zero v))⟩
  have zc : ∀ l (v : Fin c.N ⊕ Fin m ⊕ Fin D.n × Fin D.n → ℂ), v ∘ Sum.inl ∈ c.Ω → eval (θ (c.pt (v ∘ Sum.inl))) h ≠ 0 →
      Sum.elim (φ l (v ∘ Sum.inl)) (v ∘ Sum.inr) ∈ w091238 m (w255389 θ c₀ V) (D.v132842 D.y₀) →
      c.pt (v ∘ Sum.inl) ∈ V ∧ w408743 D (c.pt (v ∘ Sum.inl)) (w914363 l fun i => v (.inr (.inl i))) := fun l v u x z => by
    obtain ⟨x0, x1, -, w838305, w862646, -⟩ := w120277 _ u x
    exact (w016158.1 z).imp (w575652 _ (c.bij.1 _ u).1 x0) (w382937 x1 w838305 w862646 _ _).1
  have G : ∀ n, w810138.F.dim D.X (w357546 θ) (W n) = w + 1 ∧ w810138.F.dim D.X (w357546 θ) (S n) = m ∧
      ¬ W n ⊆ {y ∈ D.X | eval (θ y) h = 0} → ∃ (l : Option (Fin m) × Option (Fin m) → w427199 D.n ℂ) (j : Fin (w + 1) → κ)
      (s : (Fin (w + 1) → ℂ) → Fin c.N ⊕ Fin m ⊕ Fin D.n × Fin D.n → ℂ) (W' : Set (w295602 D.n ℝ)), w810138.F.v556251 D.X (w357546 θ) W' ∧
      {y ∈ D.X | eval (θ y) h = 0} ⊆ W' ∧ (∀ y ∈ V, y ∉ W' → ∀ z, w408743 D y (w914363 l z) → y ∈ W n) ∧ AnalyticAt ℂ s 0 ∧
      ∀ᶠ τ in 𝓝 0, (s τ ∘ Sum.inl ∈ c.Ω ∧ c.pt (s τ ∘ Sum.inl) ∉ W') ∧
        Sum.elim (φ l (s τ ∘ Sum.inl)) (s τ ∘ Sum.inr) ∈ w091238 m (w255389 θ c₀ V) (D.v132842 D.y₀) ∧
        ∀ i, v343061 θ c₀ (c.pt (s τ ∘ Sum.inl)) (j i) = v343061 θ c₀ (c.pt (s 0 ∘ Sum.inl)) (j i) + τ i := fun n ⟨e1, e2, w694113⟩ => by
    obtain ⟨⟨U, y, o, w459056⟩, sub⟩ := (hS n).1
    obtain ⟨f1, f2⟩ := w399631 _ (w674330 _ _ hV.1 (s0.1 _ (hS n).1.1).1)
    obtain ⟨w207706, w816711⟩ := w514551 _ ((f1.diff (t := {W n})).insert {y ∈ D.X | eval (θ y) h = 0}) (by
      rintro _ (rfl | u); exacts [w733844 g1, u.1.1.1.1])
    have w582664 := subset_sUnion_of_mem (mem_insert {y ∈ D.X | eval (θ y) h = 0}
      ({Y | Maximal (fun Y => w810138.F.w989219 D.X (w357546 θ) Y ∧ Y ⊆ V ∩ S n) Y} \ {W n}))
    have sc := sec D M κ θ 𝒯 m0 w894543 bs c (W n) _ c₀ U y (op n).1 w207706 (fun u => by
      obtain ⟨Y, rfl | ⟨w223984, y2⟩, v⟩ := w816711 _ (op n).1 u
      · exact w694113 v
      have x := v.ssubset_of_ne (Ne.symm y2)
      have x1 := ((op n).2.2 Y w223984.1.1 x (w223984.1.2.trans inter_subset_left)).trans_le (dl (hS n).1.1 (w223984.1.2.trans inter_subset_right))
      have w838305 := (w760360 _ (op n).1).2 Y w223984.1.1 x
      rw [w309973 (hS n)] at x1
      omega) (fun x u v => h0 x u fun z => v (w582664 ⟨u, z⟩)) o (w459056 ▸ sub)
    rw [e1] at sc
    obtain ⟨γ, w674276, j, s, a1, a2, a3, w560602⟩ := sc
    obtain ⟨o', w033666, w574061, -⟩ := w599009 D D _ U y ((lv D M).2 γ (((lv D M).1 γ).1 w674276).1) o
    have ch := w333150 D c _ _ o'
    rw [w574061, ← (alg U y o).2, ← w459056, e2, ← w033666, w555126] at ch
    obtain ⟨l, η, R, c1, c2⟩ := ch
    have w531508 := a1.continuousAt.eventually (w955998 w207706 _ a2 a3)
    have nz := fun v (u : v ∈ c.Ω) => mt fun z : eval (θ (c.pt v)) h = 0 => @w582664 (c.pt v) ⟨(c.bij.1 v u).1, z⟩
    refine ⟨l, j, fun τ => Sum.elim (s τ) (Sum.elim (η (s τ)) fun p => (R (s τ) * (H (s τ))⁻¹ * D.v132842 D.y₀) p.1 p.2), _, w207706, w582664,
      fun x u v z q => ?_, analyticAt_pi_iff.2 ?_, (w531508.and w560602).mono fun τ u => ⟨u.1, ?_, u.2.2⟩⟩
    · obtain ⟨x', w087246, rfl⟩ := c1 x (w986635 hV.1 u) z q
      obtain ⟨Y, w223984, y2⟩ := f2.subset ⟨u, w459056.superset ⟨γ, w674276, x', w087246, rfl⟩⟩
      exact by_contra fun nn => v ⟨Y, Or.inr ⟨w223984, fun e => nn (e.subset y2)⟩, y2⟩
    · have x := w120277 _ a2 (nz _ a2 a3)
      rintro (i | i | p)
      exacts [analyticAt_pi_iff.1 a1 i, analyticAt_pi_iff.1 ((c2 _ a2).1.comp a1) i,
        (((w964983.mul (c2 _ a2).2.1 (w964983.v308409 x.2.2.1 x.2.1)).mul (w964983.const _)) p.1 p.2).comp a1]
    obtain ⟨x0, x1, -, w838305, w862646, -⟩ := w120277 _ u.1.1 (nz _ u.1.1 u.1.2)
    exact w016158.2 ⟨fun f v => v _ ⟨_, ⟨(op n).2.1 u.2.1.1, x0⟩, rfl⟩, (w382937 x1 w838305 w862646 _ _).2 ((c2 _ u.1.1).2.2 u.2.1.2)⟩
  have : Nonempty κ := ⟨c₀⟩
  choose! l j s W' w979360 G2 w792351 w172155 w557516 using G
  obtain ⟨j₀, hj⟩ := w596902 𝒰 j finite_univ fun _ => trivial
  obtain ⟨A, hA⟩ := w466859 (w255389 θ c₀ V : Set (MvPolynomial κ ℂ))
  have P := hw.and (hm.and hh)
  obtain ⟨l₀, β, t₀, w277002, w747348, w583709, w462446, b, w810668, w623347⟩ := w314632 w999659 F (Sum.inl ∘ Sum.inl ∘ some) j₀ 𝒰 l s (w678892 m (w255389 θ c₀ V) (D.v132842 D.y₀))
    ((countable_iUnion fun U => (𝓡 U).countable_toSet).union (A.countable_toSet.image (rename Sum.inr)))
    ((P.and hj).mono fun n u => ⟨w172155 n u.1, ⟨(w557516 n u.1).self_of_nhds.1.1, fun z => (w557516 n u.1).self_of_nhds.1.2
      (G2 n u.1 ⟨(c.bij.1 _ (w557516 n u.1).self_of_nhds.1.1).1, z⟩)⟩, (w557516 n u.1).mono fun τ v => ⟨v.2.1, u.2 ▸ v.2.2⟩⟩)
  have hβ : w810138.w750543 β := differentiableOn_pi.1 w747348.differentiableOn
  have w754461 : D.w676963 fun t => c.pt (β t ∘ Sum.inl) := ⟨fun i => (DifferentiableOn.fun_sum (u := Finset.univ) fun r _ =>
    (hβ (.inl r)).const_mul (c.B i r)).congr fun t u =>
      (congrFun (c.bij.2 _ (c.bij.1 _ (w462446 t u).1.1).1).2.2 i).symm.trans (by rw [(c.bij.1 _ (w462446 t u).1.1).2]; rfl),
    fun t u => (c.bij.1 _ (w462446 t u).1.1).1, t₀, w277002, fun e => w583709 (congrArg (v343061 θ c₀) e)⟩
  have w010263 := fun t u => (w120277 _ (w462446 t u).1.1 (w462446 t u).1.2).1
  obtain ⟨U, o, u1, w780697⟩ := as D M κ θ 𝒯 m0 w894543 bs _ c₀ w754461 w010263
  have w837989 : ∀ p : Fin D.n × Fin D.n, ∃ f : MvPolynomial (Fin m) ℂ, ∀ z, eval z f = w914363 l₀ z p.1 p.2 := fun p =>
    ⟨∑ a : Option (Fin m) × Option (Fin m), a.1.elim 1 X * a.2.elim 1 X * C (l₀ a p.1 p.2), fun z => by
      simp only [w914363, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul, eval_C]
      exact Finset.sum_congr rfl fun ⟨a, a'⟩ _ => by cases a <;> cases a' <;> simp⟩
  have hq : w810138.w750543 (w810138.w536605 fun t => w914363 l₀ fun i => β t (.inr (.inl i))) := fun p => (w837989 p).elim fun f e =>
    DifferentiableOn.congr (fun t u => (w007236 (γ := fun t i => β t (.inr (.inl i)))
      (fun i => analyticAt_pi_iff.1 (w747348 t u) _) f).differentiableAt.differentiableWithinAt) fun t _ => (e _).symm
  have w011199 := w780697 _ b (w043879 D _ _ _ w754461 hq (fun t u => (zc l₀ _ (w462446 t u).1.1 (w462446 t u).1.2 (w462446 t u).2).2)
    ((t1 _ _ _ (fun t i => β t (.inr (.inl i))) _ (fun i => hβ _) hq (w072893 _)).2 fun p => (w837989 p).elim fun f e =>
      ⟨Polynomial.X - Polynomial.C f, ⟨0, Metric.mem_ball_self one_pos, ((Polynomial.monic_X_sub_C f).map _).ne_zero⟩,
        fun t _ => by simp [e, w810138.w536605]⟩)) w810668
  rw [Fintype.card_fin, r1 U _ o] at w011199
  have z0 := Metric.mem_ball_self (x := (0 : ℂ)) one_pos
  have w080042 : ∀ p ∈ D.X, ∀ q ∈ D.X, θ p c₀ ≠ 0 → θ q c₀ ≠ 0 → ((∀ f ∈ 𝓡 U, eval (Sum.elim (v343061 θ c₀ p) (v343061 θ c₀ q)) f = 0) ↔
      ∃ y, D.w496948 U y ∧ p ∈ w059429 (D.w499190 M) {y} ∧ q ∈ w059429 (D.w499190 M) (D.v460018 U y)) :=
    fun p u q v x y => by rw [w489201, w489201]; exact r2 U p u q v _ _ (inv_ne_zero x) (inv_ne_zero y)
  refine ⟨U, (P.and w623347).mono fun n u => ?_⟩
  obtain ⟨τ, ⟨Y, w223984, y2, w501625⟩, v⟩ := (u.2.and_eventually (w557516 n u.1)).exists
  have w043532 := (c.bij.1 _ v.1.1).1
  have w564119 : ∀ q ∈ Y, q ∈ zeroLocus ℂ (w255389 θ c₀ V) := fun q x => (hA q).1 fun f y => (w300128 _ q f).symm.trans
    ((y2 q x).1 _ (Or.inr ⟨f, y, rfl⟩) ((w300128 _ _ f).trans ((hA _).2 (w462446 t₀ w277002).2.1 f y)))
  have w492572 : ∃ y ∈ W n, θ y c₀ ≠ 0 := (not_subset.1 u.1.2.2).imp fun y v =>
    ⟨v.1, h0 y (w986635 (op n).1.1 v.1) fun x => v.2 ⟨w986635 (op n).1.1 v.1, x⟩⟩
  have w488934 : vanishingIdeal ℂ Y ≤ w255389 θ c₀ (W n) := by_contra fun nn => by
    obtain ⟨g, w586492, w656176⟩ := w513583 w456038 (w475049.1 _ (op n).1 w492572).1 (left_lt_sup.2 nn) ((w595371 _ c₀ (op n).1 w492572).symm.trans u.1.1).le j₀
    refine w586492 (w501625 _ ((continuous_pi fun i => continuous_apply (Sum.inl i)).continuousAt.eventually
      (w955998 (w979360 n u.1) _ v.1.1 v.1.2)) g fun x w802905 w538570 w179563 => (eval_rename j₀ (v343061 θ c₀ (c.pt (x ∘ Sum.inl))) g).symm.trans ?_)
    have nz : eval (θ (c.pt (x ∘ Sum.inl))) h ≠ 0 := fun z => w802905.2 (G2 n u.1 ⟨(c.bij.1 _ w802905.1).1, z⟩)
    have z := zc _ x w802905.1 nz w538570
    exact (show w255389 θ c₀ (W n) ⊔ vanishingIdeal ℂ Y ≤ RingHom.ker (eval (v343061 θ c₀ (c.pt (x ∘ Sum.inl)))) from sup_le
      (fun f y => y _ ⟨_, ⟨w792351 n u.1 _ z.1 w802905.2 _ z.2, (w120277 _ w802905.1 nz).1⟩, rfl⟩) fun f y => y _ w179563) w656176
  generalize hp : c.pt (s n τ ∘ Sum.inl) = p at w043532
  let 𝒞 := ⋃ y ∈ {y | D.w496948 U y ∧ p ∈ w059429 (D.w499190 M) {y}},
    {Y | Maximal (fun Y => w810138.F.w989219 D.X (w357546 θ) Y ∧ Y ⊆ V ∩ w059429 (D.w499190 M) (D.v460018 U y)) Y}
  have : Countable (w427199 D.n ℤ) := inferInstanceAs (Countable (Fin D.n → Fin D.n → ℤ))
  have : Countable (w473129 D.n) := Units.val_injective.countable
  have w591178 : 𝒞.Countable := Countable.biUnion ((countable_range fun γ : w473129 D.n => v089970 γ p).mono fun y ⟨_, γ, _, _, e, e'⟩ =>
    mem_range.2 ⟨γ⁻¹, by rw [e', e]; exact (w963817 _ _ _).symm.trans (by rw [inv_mul_cancel, v834731])⟩)
    fun y x => (w399631 _ (w674330 _ _ hV.1 (alg U y x.1).1.1)).1.countable
  have w321856 : ∀ E, w810138.F.w989219 D.X (w357546 θ) E → (∃ y ∈ E, θ y c₀ ≠ 0) → ∀ 𝒟 ⊆ 𝒞, (∀ y ∈ E, θ y c₀ ≠ 0 → y ∈ ⋃₀ 𝒟) →
      ∃ C ∈ 𝒟, E ⊆ C := fun E e1 ⟨y, e2, w694113⟩ 𝒟 w033666 w574061 => by
    obtain ⟨C, rfl | x, x'⟩ := w511153 E _ e1 ((w591178.mono w033666).insert {y ∈ D.X | eval (θ y) (X c₀) = 0}) (by
      rintro _ (rfl | x)
      exacts [w733844 (isHomogeneous_X ℂ c₀), (mem_iUnion₂.1 (w033666 x)).elim fun _ z => z.2.1.1.1]) fun y x => by
        rw [sUnion_insert]
        exact or_iff_not_imp_left.2 fun z => w574061 y x fun z' => z ⟨w986635 e1.1 x, (eval_X _).trans z'⟩
    exacts [absurd ((eval_X _).symm.trans (x' e2).2) w694113, ⟨C, x, x'⟩]
  obtain ⟨C, ⟨c1, c2⟩, w915672⟩ := w321856 _ (op n).1 w492572 {C ∈ 𝒞 | b + w ≤ w810138.F.dim D.X (w357546 θ) C} (sep_subset _ _) fun x x1 w838305 => by
    have w295574 := w986635 (op n).1.1 x1
    obtain ⟨Q, w087246, w105579, w358612, w862949⟩ := (y2 (v343061 θ c₀ x) (w223984.subset fun f y => w488934 y _ ⟨x, ⟨x1, w838305⟩, rfl⟩)).2
    obtain ⟨e1, e2⟩ := (w475049.2 Q ((show w255389 θ c₀ D.X ≤ w255389 θ c₀ V from vanishingIdeal_anti_mono (image_mono fun _ z =>
      ⟨w986635 hV.1 z.1, z.2⟩)).trans (le_trans (b := vanishingIdeal ℂ (zeroLocus ℂ Q)) (fun f y z z' => w564119 z (w862949 z') f y) (IsPrime.vanishingIdeal_zeroLocus (K := ℂ) Q).le))).2 w087246
      ((bs.model.w344779 x w295574).imp fun T t => ⟨t.1, fun y => t.2 (by
        simpa [v343061, Finset.prod_eq_zero_iff, w838305] using w358612 _ y)⟩)
    have w274113 : x ∈ v246913 D.X θ Q := ⟨w295574, fun f y k e => (mul_eq_zero.1 ((hom e _ _).symm.trans ((congrArg (eval · f)
      (w489201 θ c₀ x).symm).trans (w358612 f y)))).resolve_left (pow_ne_zero _ (inv_ne_zero w838305))⟩
    obtain ⟨C, c1, c2⟩ := w321856 _ e1 ⟨x, w274113, w838305⟩ 𝒞 subset_rfl fun q w617143 w020316 => by
      have w117776 := w862949 (a := v343061 θ c₀ q) fun f y => e2.ge y _ ⟨q, ⟨w617143, w020316⟩, rfl⟩
      obtain ⟨y, w802905, w538570, w179563⟩ := (w080042 p w043532 q w617143.1 (hp ▸ h0 _ (hp ▸ w043532) fun z => v.1.2 (G2 n u.1 ⟨hp ▸ w043532, z⟩)) w020316).1 fun f y =>
        hp ▸ (y2 _ w117776).1 f (Or.inl (mem_iUnion.2 ⟨U, y⟩)) ((w080042 _ (w754461.2.1 0 z0) _ (w754461.2.1 t₀ w277002) (w010263 0 z0) (w010263 t₀ w277002)).2
          ⟨_, o, w828154 _ _ rfl, w828154 _ _ (u1 t₀ w277002)⟩ f y)
      obtain ⟨C, c1, c2⟩ := (w399631 _ (w674330 _ _ hV.1 (alg U y w802905).1.1)).2.subset ⟨w575652 q w617143.1 w020316 (w564119 _ w117776), w179563⟩
      exact ⟨C, mem_iUnion₂.2 ⟨y, ⟨w802905, w538570⟩, c1⟩, c2⟩
    exact ⟨C, ⟨c1, (w105579.trans ((w595371 _ c₀ e1 ⟨x, w274113, w838305⟩).trans (congrArg _ e2)).ge).trans (w532452 _ _ c2)⟩, c2 w274113⟩
  obtain ⟨y, ⟨w802905, -⟩, w905775⟩ := mem_iUnion₂.1 c1
  have d1 := dl ⟨U, y, w802905, rfl⟩ (w905775.1.2.trans inter_subset_right)
  have d2 := ((alg U y w802905).2.trans (r1 U y w802905))
  have d3 := u.1.1
  have w485701 := u.1.2.1
  obtain rfl : W n = C := by_contra fun nn => by
    have := (op n).2.2 C w905775.1.1 (w915672.ssubset_of_ne nn) (w905775.1.2.trans inter_subset_left)
    rw [w309973 (hS n)] at this
    omega
  exact ⟨y, w802905, w124154 (s0.1 _ (hS n).1.1) (alg U y w802905).1 ((hS n).2 ⟨⟨U, y, w802905, rfl⟩, w905775.1.2.trans inter_subset_right⟩) (by omega)⟩

end w581521.G
