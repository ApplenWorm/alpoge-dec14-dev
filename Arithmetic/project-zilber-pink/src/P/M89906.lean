import P.M02817
import P.M78705
import P.M75322
import P.M51579
import P.M28192

set_option autoImplicit false
noncomputable section
namespace w228282.w334846
open Matrix Complex w810138 Filter Topology Metric MvPolynomial w228282.N
open w056784 (w334230)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {𝔲 : Sub r}

abbrev w218667 (n : ℕ) := (w613553 n × w613553 n) × w613553 n × w613553 n
def box (n Y : ℕ) : Finset (w218667 n → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-Y) Y
def v202846 (H : w218667 (g + r) → ℤ) : Set (w300491 (g + r)) := {T ∈ w982834 g r | w779923 T ∈ w996675 fun x => (H x : ℂ)}
def w348179 (g r e : ℕ) : Prop := ∀ (𝔥 : Lie (g + r)) T N, w334230 T → w668408 𝔥 T → w117227 𝔥 N →
  ∃ h : w613553 (g + r) × w613553 (g + r) → v460876 (g + r) ℤ, (∀ k i j, |h k i j| ≤ (N + 2) ^ e) ∧
    v015092 𝔥 = Submodule.span ℂ (Set.range fun k => toC (v886128 (h k)))
def w888873 (g r M δ K : ℕ) : Prop := ∀ (L β : Type) (S : Finset (w300491 (g + r))) (f : β → MvPolynomial (w247873 g r M) ℂ)
  (Q : L → MvPolynomial (Empty ⊕ v297605 (g + r)) ℂ), (∀ k, w299695.w042895 Set.univ δ (f k)) → (∀ l, (Q l).totalDegree ≤ δ) →
  (∀ p ∈ S, w334230 p ∧ (∀ k, eval (co M p) (f k) = 0) ∧ ∀ d l, eval (Sum.elim d (v676901 p)) (Q l) = 0) → K < S.card →
  ∃ p ∈ S, ∃ T : ℂ → w300491 (g + r), w481202 T ∧ T 0 = p ∧ (∃ t ∈ ball (0 : ℂ) 1, T t ≠ p) ∧
    ∀ t ∈ ball (0 : ℂ) 1, (∀ k, eval (co M (T t)) (f k) = 0) ∧ ∃ d, ∀ l, eval (Sum.elim d (v676901 (T t))) (Q l) = 0
theorem v627290 (G : w486896) (l : w326116) (b : w920562) : w228282.B.v479324 :=
  ⟨G.f.w586532, G.f.w524808, G.f.w079256, l.w057649, l.w051665, l.w176739, l.w751528, b.w450594, b.hB1, b.w819153⟩

section
variable (D : v974137 g r M 𝔲) {w δ : ℕ} (c₀ : Fin D.n) (j : Fin w → Fin D.n) (s : Fin w → ℂ) (Z : w380327 g r M 𝔲)
def v795964 : Set (w300491 (g + r)) := {T ∈ Z.v129527 ∩ Z.Z | D.θ T c₀ ≠ 0 ∧ F.v343061 D.θ c₀ T ∘ j = s}
variable (d1 : ∀ i, (D.α i).degree ≤ δ) (d2 : ∀ i, (Z.β' i).degree ≤ δ)
include d1 d2
theorem w210809 : ∃ (β β' : Type) (_ : Finite β') (f : β → MvPolynomial (w247873 g r M) ℂ) (u : β' → MvPolynomial (w247873 g r M) ℂ),
    (∀ k, ∃ n ≤ δ, (f k).IsHomogeneous n) ∧ (∀ k, ∃ n, (u k).IsHomogeneous n) ∧ ∀ T ∈ w982834 g r,
      ((∀ k, eval (co M T) (f k) = 0) ∧ ∀ k, eval (co M T) (u k) ≠ 0) ↔ T ∈ v795964 D c₀ j s Z := by
  refine ⟨_, _, inferInstance, Sum.elim (fun i => monomial (D.α (j i)) 1 - C (s i) * monomial (D.α c₀) 1)
    fun i => monomial (Z.β i) 1 - monomial (Z.β' i) 1, Sum.elim (fun _ : Unit => monomial (D.α c₀) 1)
    (Sum.elim (fun i => monomial (Z.β i) 1) fun i => monomial (Z.β' i) 1), ?_, ?_, fun T hT => ?_⟩
  · rintro (i | i)
    exacts [⟨_, d1 c₀, (isHomogeneous_monomial 1 (D.hom (j i) c₀).1).sub ((isHomogeneous_monomial 1 rfl).C_mul _)⟩,
      ⟨_, d2 i, (isHomogeneous_monomial 1 (Z.deg i)).sub (isHomogeneous_monomial 1 rfl)⟩]
  · rintro (i | i | i) <;> exact ⟨_, isHomogeneous_monomial 1 rfl⟩
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, map_sub, map_mul, eval_C, w228282.C.w678438, one_mul, sub_eq_zero]
  exact ⟨fun ⟨⟨a1, a2⟩, a3, w560602, w531508⟩ => ⟨⟨⟨hT, fun i => ⟨w560602 i, w531508 i⟩⟩, hT, funext a2⟩, a3 (),
      funext fun i => (div_eq_iff (a3 ())).2 (a1 i)⟩, fun ⟨⟨a1, a2⟩, a3, w560602⟩ => ⟨⟨fun i => (div_eq_iff a3).1 (congrFun w560602 i),
      congrFun a2.2⟩, fun _ => a3, fun i => (a1.2 i).1, fun i => (a1.2 i).2⟩⟩
theorem w937923 (X : w228282.B.v479324) (hM : 0 < M) (h2 : 2 ∣ M) {γ : w467740 (g + r)} (h : w419489 γ) :
    ∃ (β β' : Type) (_ : Finite β') (f : β → MvPolynomial (w247873 g r M) ℂ) (u : β' → MvPolynomial (w247873 g r M) ℂ),
    (∀ k, ∃ n ≤ δ, (f k).IsHomogeneous n) ∧ ∀ T ∈ w982834 g r,
      ((∀ k, eval (co M T) (f k) = 0) ∧ ∀ k, eval (co M T) (u k) ≠ 0) ↔ v089970 γ.1 T ∈ v795964 D c₀ j s Z := by
  obtain ⟨β, β', i, f, u, a1, a2, a3⟩ := w210809 D c₀ j s Z d1 d2
  choose n n1 w570428 using a1
  choose m w066881 using a2
  choose f' w747348 w583709 using fun k => X.w400668 hM h2 h (w570428 k)
  choose u' _ w462446 using fun k => X.w400668 hM h2 h (w066881 k)
  exact ⟨β, β', i, f', u', fun k => ⟨_, n1 k, w747348 k⟩, fun T hT => (and_congr (forall_congr' fun k => w583709 k T hT)
    (forall_congr' fun k => (w462446 k T hT).not)).trans (a3 _ (X.w893910 h hT))⟩
variable {D c₀ j s Z}
theorem w942480 {T T' : w300491 (g + r)} (h : T ∈ v795964 D c₀ j s Z) (h' : T' ∈ w982834 g r) (p : w478944 (co M T) (co M T')) :
    T' ∈ v795964 D c₀ j s Z := by
  obtain ⟨β, β', i, f, u, a1, a2, a3⟩ := w210809 D c₀ j s Z d1 d2
  obtain ⟨w747348, w583709⟩ := (a3 T h.1.1.1).2 h
  refine (a3 T' h').1 ⟨fun k => ?_, fun k => ?_⟩
  · obtain ⟨n, -, e⟩ := a1 k
    exact (w858241 (θ := co M) (K := Set.univ) ⟨n, _, e, fun _ => trivial, rfl⟩ p).2 (w747348 k)
  · obtain ⟨n, e⟩ := a2 k
    exact _root_.mt (w858241 (θ := co M) (K := Set.univ) ⟨n, _, e, fun _ => trivial, rfl⟩ p).1 (w583709 k)
theorem w480184 (b : w920562) {c : ℝ} {𝒯} (hg : w767388 g M c 𝒯) {S : Set (w300491 (g + r))}
    (hc : (F.v343061 D.θ c₀ '' {τ ∈ S | D.θ τ c₀ ≠ 0 ∧ F.v343061 D.θ c₀ τ ∘ j = s}).Countable) : (S ∩ v795964 D c₀ j s Z).Countable := by
  refine (hc.biUnion (t := fun x _ => {T ∈ v795964 D c₀ j s Z | F.v343061 D.θ c₀ T = x}) fun x _ => ?a).mono ?b
  case b => exact fun T h => Set.mem_iUnion₂.2 ⟨F.v343061 D.θ c₀ T, ⟨T, ⟨h.1, h.2.2⟩, rfl⟩, h.2, rfl⟩
  rcases Set.eq_empty_or_nonempty {T ∈ v795964 D c₀ j s Z | F.v343061 D.θ c₀ T = x} with e | ⟨T₁, a1, rfl⟩
  · rw [e]; exact Set.countable_empty
  have : Countable (v460876 (g + r) ℤ) := inferInstanceAs (Countable (_ → _ → ℤ))
  refine ((Set.countable_univ (α := w467740 (g + r))).image2 ((b.w404797 g r M c 𝒯 hg 𝔲 D).2 Z T₁ a1.1.1).2.1
    fun γ T => v089970 γ.1 T).mono fun T ⟨a2, e⟩ => ?_
  obtain ⟨γ, w747348, T', w583709, rfl⟩ := (D.sep T₁ a1.1.1.1 T a2.1.1.1).1 ⟨D.θ T c₀ / D.θ T₁ c₀, div_ne_zero a2.2.1 a1.2.1,
    funext fun k => ((div_eq_iff a2.2.1).1 (congrFun e k)).trans (by
      simp only [F.v343061, Pi.smul_apply, smul_eq_mul, v974137.θ]; ring)⟩
  exact ⟨γ, trivial, T', ⟨w583709, (w942480 d1 d2 a2 w583709.1
    (w203803 ((((b.w860498 g r M c 𝒯 hg).mem _).1 w747348).2 T' w583709.1))).1.2⟩, rfl⟩
end

variable (G : w486896) (l : w326116) (b : w920562) (w057762 : w810138.N.w679189) {c : ℝ} {𝒯 : Finset (Finset (w529675 g M))} (hg : w767388 g M c 𝒯)
  {e N : ℕ} (ms : w348179 g r e) {Γ : Finset (w467740 (g + r))} (hΓ : ∀ γ, w419489 γ → ∃ γ' ∈ Γ, w419489 γ' ∧ γ'⁻¹ * γ ∈ w457624 g r M)
  (D : v974137 g r M 𝔲)
include G l b w057762 hg ms hΓ
theorem w225675 {S : Set (w300491 (g + r))} (h : D.w632472 S N) {q : w300491 (g + r)} (hq : q ∈ S) : ∃ δ ∈ Γ, ∃ H ∈ box (g + r) ((N + 2) ^ e), ∃ y,
    w419489 δ ∧ w334230 y ∧ y ∈ v202846 H ∧ w273579 Empty ((4 * ((g + r) * (g + r)) + 1) * 2) (w996675 fun x => (H x : ℂ)) ∧
      w478944 (co M q) (co M (v089970 δ⁻¹.1 y)) ∧ S = w059429 (w457624 g r M) (v089970 δ⁻¹.1 '' v202846 H) := by
  have w841755 := b.w860498 g r M c 𝒯 hg
  obtain ⟨𝔥, T, a₀, z, rfl⟩ := h
  obtain ⟨ε, e1, x, hx, rfl⟩ := hq
  have a := a₀.w784722.1 hx
  rw [← a₀.w898133 a]
  obtain ⟨γ, hγ, red⟩ := w228282.w556393.w709523 G.f.w586532 l.w057649 l.w051665 l.w176739 w057762 a.1
  obtain ⟨w643958, w391106⟩ := w648601 G γ 𝔥
  obtain ⟨t1, -, t⟩ := w120770 G l hγ w391106
  obtain ⟨δ, hδ, i, m⟩ := hΓ γ hγ
  have a' := (t x a.1).2.1 a
  obtain ⟨h, h1, h2⟩ := ms _ _ N red a' (t1 N z)
  have dt : w996675 (fun x => (h x.1 x.2.1 x.2.2 : ℂ)) = v015092 w643958 := (congrArg (Submodule.span ℂ <| Set.range ·)
    (funext fun k => Matrix.ext fun i j => (Rat.cast_intCast _).symm)).trans h2.symm
  have w293545 : v202846 (fun x => h x.1 x.2.1 x.2.2) = v089970 γ.1 '' v460018 𝔥 x := by
    rw [(t x a.1).2.2.1, v202846, dt]
    exact Set.ext fun y => ⟨fun b => a'.w784722.2 ⟨b.1, a'.2.1, b.2⟩, fun b => ⟨b.1, (a'.w784722.1 b).2.2⟩⟩
  refine ⟨δ, hδ, fun x => h x.1 x.2.1 x.2.2, Fintype.mem_piFinset.2 fun x => Finset.mem_Icc.2 (abs_le.1 (by
    exact_mod_cast h1 x.1 x.2.1 x.2.2)), v089970 γ.1 x, i, red, w293545.ge ⟨x, w529582 _ a.1, rfl⟩, dt ▸ w736714 l _ a', ?_, ?_⟩
  · rw [← w963817 G l hγ (w208700 l i) a.1]
    exact w228282.C.w864450 (w203803 (((w841755.mem _).1 e1).2 x a.1)) (((w841755.mem _).1 m).2 x a.1)
  · rw [w293545, Set.image_image, Set.image_congr fun y (h : y ∈ v460018 𝔥 x) => (w963817 G l hγ (w208700 l i) h.1).symm]
    symm
    refine Set.Subset.antisymm (w228282.C.w573963 G l (fun _ h => h.1) ?_) (w228282.C.w573963 G l ?_ fun y hy =>
      ⟨_, inv_mem m, _, ⟨y, hy, rfl⟩, (w303234 G l (w822929 l m) hy.1).symm⟩) <;> rintro _ ⟨y, hy, rfl⟩
    exacts [⟨_, m, y, hy, rfl⟩, w893910 G l (w822929 l m) hy.1]

theorem w342260 (N : ℕ) : {S | D.w060384 S ∧ D.w632472 S N}.ncard ≤ Γ.card * (box (g + r) ((N + 2) ^ e)).card := by
  classical
  rw [← Finset.card_product]
  refine le_trans (Set.ncard_le_ncard (fun S h => ?_) (Finset.finite_toSet _)) ((Set.ncard_coe_finset _).trans_le
    (Finset.card_image_le (f := fun x => w059429 (w457624 g r M) (v089970 x.1⁻¹.1 '' v202846 x.2))))
  obtain ⟨𝔥, T, a, -, e⟩ := id h.2
  obtain ⟨δ, a1, H, a2, -, -, -, -, -, -, a3⟩ := w225675 G l b w057762 hg ms hΓ D h.2 (e.ge (w884074 _ (w529582 _ a.1)))
  exact Finset.mem_image.2 ⟨(δ, H), Finset.mem_product.2 ⟨a1, a2⟩, a3.symm⟩

theorem w283463 {δ K w : ℕ} (w361913 : w888873 g r M δ K) (d1 : ∀ i, (D.α i).degree ≤ δ) (d3 : (4 * ((g + r) * (g + r)) + 1) * 2 ≤ δ)
    {S : Set (w300491 (g + r))} (cl : F.v556251 (w982834 g r) D.w357546 S) (h : D.w632472 S N) (c₀ : Fin D.n) (j : Fin w → Fin D.n)
    (s : Fin w → ℂ) (hc : (F.v343061 D.θ c₀ '' {τ ∈ S | D.θ τ c₀ ≠ 0 ∧ F.v343061 D.θ c₀ τ ∘ j = s}).Countable)
    (Q : Finset (w300491 (g + r))) (h1 : ∀ p ∈ Q, p ∈ S ∧ D.θ p c₀ ≠ 0 ∧ F.v343061 D.θ c₀ p ∘ j = s)
    (h2 : ∀ p ∈ Q, ∀ q ∈ Q, w478944 (D.θ p) (D.θ q) → p = q) :
    Q.card ≤ K * (Fintype.card (w570889 r → w529675 g M) * (Γ.card * (box (g + r) ((N + 2) ^ e)).card)) := by
  classical
  have w841755 := b.w860498 g r M c 𝒯 hg
  choose Z w617143 w020316 using w228282.C.w335968 (g := g) (M := M) D.symm
  have d2 : ∀ o i, ((Z o).β' i).degree ≤ δ := fun o i => (w617143 o i).trans_le (by omega)
  obtain ⟨n, hn⟩ := w228282.C.w995024 D
  have key : ∀ p : Q, ∃ o, ∃ γ ∈ Γ, ∃ H ∈ box (g + r) ((N + 2) ^ e), ∃ y, w419489 γ ∧ w334230 y ∧ y ∈ v202846 H ∧
      w273579 Empty ((4 * ((g + r) * (g + r)) + 1) * 2) (w996675 fun x => (H x : ℂ)) ∧ S = w059429 (w457624 g r M) (v089970 γ⁻¹.1 '' v202846 H) ∧
      v089970 γ⁻¹.1 y ∈ v795964 D c₀ j s (Z o) ∧ w478944 (D.θ p) (D.θ (v089970 γ⁻¹.1 y)) := fun ⟨p, hp⟩ => by
    obtain ⟨a1, a2, a3⟩ := h1 p hp
    have m := w368519 cl a1
    choose o ho using (w841755.off p m).2
    obtain ⟨w462446, -, -, _, -, w810668⟩ := (b.w404797 g r M c 𝒯 hg 𝔲 D).2 _ p (w020316 o p m ho)
    obtain ⟨-, -, -, w570428⟩ := ((l.w556812 g r).2.2 p m).2.2.2.2.2 𝔲 D.symm
    obtain ⟨q, w087246, w105579⟩ : ∃ q ∈ v460018 (v482476 g 𝔲) p, q ∈ (Z o).Z :=
      ⟨_, w570428.ge ⟨_, (w810668.self_of_nhdsWithin m).1, rfl⟩, (w810668.self_of_nhdsWithin m).2⟩
    have w817409 : w478944 (D.θ p) (D.θ q) := (D.sep p m q w087246.1).2 (w884074 _ w087246)
    obtain ⟨γ, hγ, H, hH, y, i, w223984, y2, w501625, w822701, w372155⟩ := w225675 G l b w057762 hg ms hΓ D h (w418514 cl a1 w087246.1 w817409)
    refine ⟨o, γ, hγ, H, hH, y, i, w223984, y2, w501625, w372155, w942480 d1 (d2 o) ⟨⟨w462446 w087246, w105579⟩, ?_⟩ (w893910 G l (w208700 l i) w223984.1) w822701,
      w228282.C.w864450 w817409 (w228282.C.w225183 hn w822701)⟩
    obtain ⟨t, t0, e⟩ := w817409
    refine ⟨by rw [e]; exact mul_ne_zero t0 a2, Eq.trans (funext fun k => ?_) a3⟩
    simp only [Function.comp, F.v343061, e, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ t0]
  choose o γ w456038 H w475049 y w303567 w824431 w353047 w629055 w839076 w670006 w085402 using key
  rw [← Fintype.card_coe Q, ← Finset.card_univ (α := Q), ← Finset.card_univ (α := w570889 r → w529675 g M), ← Finset.card_product,
    ← Finset.card_product]
  refine Finset.card_le_mul_card_image_of_maps_to (f := fun p => (o p, γ p, H p)) (fun p _ => Finset.mem_product.2
    ⟨Finset.mem_univ _, Finset.mem_product.2 ⟨w456038 p, w475049 p⟩⟩) K fun x _ => not_lt.1 fun hC => ?_
  obtain ⟨p₁, U, hC, hU⟩ : ∃ (p₁ : Q) (U : Finset Q), K < U.card ∧ ∀ p ∈ U, o p = o p₁ ∧ γ p = γ p₁ ∧ H p = H p₁ := by
    obtain ⟨p₁, hp₁⟩ := Finset.card_pos.1 (Nat.zero_lt_of_lt hC)
    exact ⟨p₁, _, hC, fun p hp => by
      simpa only [Prod.mk.injEq] using (Finset.mem_filter.1 hp).2.trans (Finset.mem_filter.1 hp₁).2.symm⟩
  obtain ⟨𝒬, w087246, w105579⟩ := w629055 p₁
  obtain ⟨β, β', _, f, u, f1, f2⟩ := w937923 D c₀ j s (Z (o p₁)) d1 (d2 _) (v627290 G l b) hg.w441847.1
    (dvd_trans ⟨2, rfl⟩ hg.w441847.2.1) (w208700 l (w303567 p₁))
  have w207706 := fun p hp => (f2 _ (w824431 p).1).2 (by rw [← (hU p hp).1, ← (hU p hp).2.1]; exact w670006 p)
  obtain ⟨_, a, T, t1, t2, ⟨t, w823203, w748634⟩, w874698⟩ := w361913 𝒬 β (U.image y) f Subtype.val (fun k => ⟨f1 k, fun _ => trivial⟩)
    (fun P => (w087246 P.1 P.2).trans d3) (Finset.forall_mem_image.2 fun p hp => ⟨w824431 p, (w207706 p hp).1,
      fun d P => (w105579 d _ (w824431 p).1).2 (by rw [← (hU p hp).2.2]; exact (w353047 p).2) P.1 P.2⟩) (by
      rwa [Finset.card_image_of_injOn fun p hp p' hp' e => Subtype.ext (h2 _ p.2 _ p'.2 (w228282.C.w864450 (w085402 p) (by
        rw [e, (hU p hp).2.1, ← (hU p' hp').2.1]; exact w203803 (w085402 p'))))])
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 a
  refine w748634 ((w895102 t1.1 ((w480184 d1 (d2 (o p₁)) b hg hc).image (v089970 (γ p₁).1)) ?_ t w823203).trans t2)
  filter_upwards [ball_mem_nhds (0 : ℂ) one_pos, eventually_all.2 fun k =>
    (w690205 (w356429 b t1 M) (u k) 0 (mem_ball_self one_pos)).continuousAt.eventually_ne (y := 0)
      (show eval (co M (T 0)) (u k) ≠ 0 by rw [t2]; exact (w207706 p hp).2 k)] with t a1 a2
  have m := t1.2 t a1
  obtain ⟨a3, d, w560602⟩ := w874698 t a1
  have := w303234 G l (w208700 l (w303567 p₁)) m
  rw [inv_inv] at this
  exact ⟨_, ⟨(w839076 p₁).ge (w884074 _ ⟨_, ⟨m, (w105579 d _ m).1 fun P h => w560602 ⟨P, h⟩⟩, rfl⟩), (f2 _ m).1 ⟨a3, a2⟩⟩, this⟩

end w228282.w334846
