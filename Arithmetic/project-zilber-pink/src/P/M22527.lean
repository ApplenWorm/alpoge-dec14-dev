import P.M84981
import P.M27418
import P.M24906
import P.M35247
set_option autoImplicit false
noncomputable section
namespace w581521.w240050.w707307.w857949
open Matrix Complex Filter Topology w172291 w524098
open w581521.w964983.P (w902096 w733844 w963817 v834731 w893910 w611667)
open v783488.w851393 (w206181)
open w964983 (v930430)
open w810138 (w478944)
open w400646 (w317114 w713768 w746218 w359074)
variable {D : w063846} (K : w151962 D) (Y : w399838.w561525.w886607 D)
def w356495 (N : ℕ) (γ : w473129 D.n) (x : w295602 D.n ℝ) (i : Fin (Y.r N)) : ℂ := w964983.v276258 D γ (Y.w N) (Y.η N · i) x
def w062698 (c : w773707 D) (N : ℕ) (B : w427199 (Y.r N) ℂ) (γ : w473129 D.n) (A : w427199 (Y.r N) ℂ) (β : w473129 D.n) : Prop :=
  ∀ i, K.J c (Y.w N) (fun x => (B *ᵥ w356495 Y N γ x) i) fun x => (A *ᵥ w356495 Y N β x) i
def w287700 (c : w773707 D) (N : ℕ) (u : w427199 D.n ℤ) (A : w427199 (Y.r N) ℂ) (γ β : w473129 D.n) : Prop :=
  w277309 (ZMod N) u * w277309 (ZMod N) γ.1 = w277309 (ZMod N) β.1 * w277309 (ZMod N) u ∧ w062698 K Y c N 1 γ A β
structure w704268 (ζ : ℂ) (c : w773707 D) (u : ℕ → w427199 D.n ℤ) : Prop where
  fix : c.σ ζ = ζ
  w403562 : K.w031389 c (Y.w 3) (Y.η 3) (Y.η 3)
  one : w217210 3 (u 3) 1
  co : ∀ N N', 0 < N' → N ∣ N' → w217210 N (u N) (u N')
  wr : ∀ N, 0 < N → w850611 (w277309 (ZMod N) (u N))
  w265582 : ∀ N, 0 < N → 3 ∣ N → ∃ A, (∀ γ ∈ D.w499190 3, ∃ β ∈ D.w499190 3, w287700 K Y c N (u N) A γ β) ∧
    ∀ β ∈ D.w499190 3, ∃ γ ∈ D.w499190 3, w287700 K Y c N (u N) A γ β
variable {K Y} {N w : ℕ} {γ β δ γ' β' : w473129 D.n} {x y : w295602 D.n ℝ} {c d : w773707 D} {A B A' B' : w427199 (Y.r N) ℂ} {f g : w585939 D} {ζ : ℂ}
  {u v : ℕ → w427199 D.n ℤ} (cn : w964983.w731612) (w040329 : w650551) (w648164 : w410158) (it : w291498) (w537118 : w964983.w388141) (c2 : F.w171972) (w314287 : 0 < N) (w447294 : 3 ∣ N)

include it in
theorem w672876 (a : f ∈ D.w414667) (b : g ∈ D.w414667) (hy : y ∈ D.X) (e : f =ᶠ[𝓝[D.X] y] g) : ∀ x ∈ D.X, f x = g x :=
  (it D f).2.2 g _ w400646.w889667 isPreconnected_connectedComponentIn (fun y m => ⟨(it D f).1.1 a.1 y m, (it D g).1.1 b.1 y m⟩) y hy e
include w648164 in
theorem w062698.mul (h : w062698 K Y c N B γ A β) (C : w427199 (Y.r N) ℂ) : w062698 K Y c N (C * B) γ (C.map c.σ * A) β := fun i => by
  have : ∀ s : Finset (Fin (Y.r N)), K.J c (Y.w N) (∑ j ∈ s, C i j • fun x => (B *ᵥ w356495 Y N γ x) j)
      (∑ j ∈ s, c.σ (C i j) • fun x => (A *ᵥ w356495 Y N β x) j) := fun s => by
    induction s using Finset.induction_on with
    | empty => simpa using w713768 w648164 (h i) 0
    | insert j s n ih =>
      rw [Finset.sum_insert n, Finset.sum_insert n]
      exact (((w648164 D K c).2.2.2.1 _ _ _ (h j)).2.2.2.2 _ _ _ _ ih).2 rfl
  refine w317114 w648164 (this Finset.univ) (fun x _ => ?_) fun x _ => ?_ <;>
  · simp only [← mulVec_mulVec, Finset.sum_apply]; rfl
include w314287 w447294
theorem v152324 {F : Fin (Y.r N) → w585939 D} (h : ∀ i, D.w387038 N (Y.w N) (F i)) : ∃ A : w427199 (Y.r N) ℂ, ∀ x ∈ D.X, ∀ i, F i x = (A *ᵥ Y.η N x) i := by
  choose P p1 p2 using fun i => (Y.bs N w314287 w447294).2.2.2.2.2 1 (F i) ((mul_one (Y.w N)).symm ▸ h i)
  choose a ha using fun i => (Submodule.mem_span_range_iff_exists_fun ℂ).1
    (MvPolynomial.homogeneousSubmodule_one_eq_span_X.le (p1 i))
  exact ⟨of a, fun x m i => by rw [p2 i x m, ← ha]; simp [mulVec, dotProduct]⟩
include w537118 in
theorem w357546 (h : β ∈ D.w499190 3) (A : w427199 (Y.r N) ℂ) (i) : D.w387038 N (Y.w N) fun x => (A *ᵥ w356495 Y N β x) i := by
  have := fun j => ((w537118 D).2.2 β _ _ (w206181 h)).2.1 N ((Y.bs N w314287 w447294).2.2.2.1 j)
  refine ⟨?_, fun γ m y hy => ?_⟩
  · have := sum_mem (S := w902096 D) fun j (_ : j ∈ Finset.univ) => (w902096 D).smul_mem (this j).1 (A i j)
    rwa [Finset.sum_fn] at this
  · beta_reduce
    rw [show w356495 Y N β (v089970 γ y) = D.w825404 (v930430 D γ) y ^ Y.w N • w356495 Y N β y from funext fun j => (this j).2 γ m y hy, mulVec_smul]; rfl
include cn
omit w314287 w447294 in
theorem w944693 (h : γ ∈ D.w499190 3) (hx : x ∈ D.X) : w356495 Y N (β * γ) x = (D.w825404 (v930430 D γ) x ^ Y.w N)⁻¹ • w356495 Y N β (v089970 γ x) :=
  funext fun _ => (Ab.w681958 cn h hx).symm.trans (div_eq_inv_mul _ _)
omit w314287 w447294 in
theorem w016286 (h : γ ∈ D.w499190 3) (hx : x ∈ D.X) (i) :
    w964983.v276258 D γ (Y.w N) (fun x => (A *ᵥ w356495 Y N β x) i) x = (A *ᵥ w356495 Y N (β * γ) x) i := by
  rw [w944693 cn h hx, mulVec_smul]; exact div_eq_inv_mul _ _
theorem w178256 (h : δ ∈ D.w499190 N) (hx : x ∈ D.X) : w356495 Y N δ x = Y.η N x :=
  funext fun i => w359074 cn ((Y.bs N w314287 w447294).2.2.2.1 i) h hx
theorem w156840 (h : γ ∈ D.w499190 3) (h' : β ∈ D.w499190 3) (e : w277309 (ZMod N) γ.1 = w277309 (ZMod N) β.1) (hx : x ∈ D.X) : w356495 Y N γ x = w356495 Y N β x :=
  funext fun i => w400646.w007183 cn ((Y.bs N w314287 w447294).2.2.2.1 i) h (w728312 (mul_mem h' (inv_mem h)) (by
    rw [Units.val_mul, map_mul, ← e, ← map_mul, Units.mul_inv, map_one])) hx
theorem v777704 (h : γ ∈ D.w499190 3) (e : ∀ x ∈ D.X, A *ᵥ w356495 Y N γ x = A' *ᵥ w356495 Y N γ x) : A = A' := Matrix.ext fun i =>
  (Fintype.linearIndependent_iffₛ.1 (Y.bs N w314287 w447294).2.2.2.2.1) _ _ (funext fun x => by
    have := congrFun (congrArg ((D.w825404 (v930430 D γ⁻¹) x ^ Y.w N)⁻¹ • ·) (e _ (w893910 (w206181 (inv_mem h)) x.2))) i
    simp only [← mulVec_smul, ← w944693 cn (inv_mem h) x.2, mul_inv_cancel, w178256 cn w314287 w447294 (one_mem _) x.2] at this
    rw [Finset.sum_apply, Finset.sum_apply]; exact this)
include c2 in
theorem v709014 (h : γ ∈ D.w499190 3) (h' : β ∈ D.w499190 3) (hx : x ∈ D.X) (a : IsUnit A) (e : A *ᵥ w356495 Y N γ x = A *ᵥ w356495 Y N β x) :
    w277309 (ZMod N) γ.1 = w277309 (ZMod N) β.1 := by
  obtain ⟨𝒯, b, -⟩ := (Y.bs N w314287 w447294).2.1
  have w630743 := pow_ne_zero (Y.w N) (w733844 cn (w206181 h) hx).1
  have w367541 := pow_ne_zero (Y.w N) (w733844 cn (w206181 h') hx).1
  obtain ⟨δ, d1, d2⟩ := (b.sep _ (w893910 (w206181 h) hx) _ (w893910 (w206181 h') hx)).1 ⟨_, div_ne_zero w367541 w630743, funext fun i =>
    ((div_eq_iff w367541).1 (congrFun (mulVec_injective_of_isUnit a e) i).symm).trans (by
      rw [w356495, w964983.v276258, Pi.smul_apply, smul_eq_mul]; ring)⟩
  rw [inv_mul_eq_one.1 (v456095 c2 (mul_mem (inv_mem h') (mul_mem (w912113 w447294 d1) h)) hx (by
    rw [w963817, w963817, ← d2, Ab.w303234])), Units.val_mul, map_mul, w751940 d1, one_mul]
include w648164 it w537118
omit cn in
theorem w062698.v153197 (h : γ ∈ D.w499190 3) (h' : γ' ∈ D.w499190 3) (a : w062698 K Y c N B γ A β) (b : w062698 K Y c N B' γ' A β) :
    ∀ x ∈ D.X, B *ᵥ w356495 Y N γ x = B' *ᵥ w356495 Y N γ' x := fun x m => funext fun i =>
  w672876 it (w357546 w537118 w314287 w447294 h B i).1 (w357546 w537118 w314287 w447294 h' B' i).1 c.ok.1 ((Ab.w399097 K w648164 (a i)).1 (b i)) x m
omit cn in
theorem w062698.r (h : β ∈ D.w499190 3) (h' : β' ∈ D.w499190 3) (a : w062698 K Y c N B γ A β) (b : w062698 K Y c N B γ A' β') :
    ∀ x ∈ D.X, A *ᵥ w356495 Y N β x = A' *ᵥ w356495 Y N β' x := fun x m => funext fun i =>
  w672876 it (w357546 w537118 w314287 w447294 h A i).1 (w357546 w537118 w314287 w447294 h' A' i).1 c.ok.2.1 ((w497653.w145165 w648164 (a i)).1 (b i)) x m
theorem w062698.det (h : γ ∈ D.w499190 3) (a : w062698 K Y c N 1 γ A β) : IsUnit A := (isUnit_iff_isUnit_det _).2 (Ne.isUnit fun z => by
  obtain ⟨v, v0, e⟩ := exists_vecMul_eq_zero_iff.2 z
  have b := a.mul w648164 (of fun _ j => c.σ.symm (v j))
  have b' := a.mul w648164 0
  rw [show (of fun _ j => c.σ.symm (v j)).map c.σ * A = (0 : w427199 (Y.r N) ℂ).map c.σ * A from Matrix.ext fun i j => by
    simpa [mul_apply, vecMul, dotProduct] using congrFun e j] at b
  have := v777704 cn w314287 w447294 h (b.v153197 w648164 it w537118 w314287 w447294 h h b')
  exact v0 (funext fun j => by simpa using congrFun₂ this j j))
theorem w062698.w512079 (h : β ∈ D.w499190 3) (a : w062698 K Y c N A γ 1 β) : IsUnit A ∧ ∀ γ β, w062698 K Y c N A γ 1 β → w062698 K Y c N 1 γ (A⁻¹.map c.σ) β := by
  obtain ⟨d, -, -, -, -, -, i⟩ := (w648164 D K c).2.2.2.2.2.2.1
  have := w062698.det (c := d) cn w648164 it w537118 w314287 w447294 h fun j => (i _ _ _).1 (a j)
  exact ⟨this, fun γ β b => by simpa only [nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 this), mul_one] using b.mul w648164 A⁻¹⟩
omit it w537118 in
theorem w287700.v122109 {u} (w : IsUnit (w277309 (ZMod N) u)) (h : β ∈ D.w499190 3) (a : w287700 K Y c N u A 1 β) : w062698 K Y c N 1 1 A 1 := fun i =>
  w317114 w648164 (a.2 i) (fun _ _ => rfl) fun x m => by
    rw [w156840 cn w314287 w447294 h (one_mem _) (w.mul_right_cancel (by rw [← a.1, Units.val_one, map_one, mul_one, one_mul])) m]
omit w314287 w447294

theorem w704268.v308409 (h : w704268 K Y ζ c u) : ∃ d v, d.σ = c.σ.symm ∧ d.y = c.y' ∧ d.y' = c.y ∧ w704268 K Y ζ d v ∧
    ∀ N, 0 < N → w277309 (ZMod N) (v N) * w277309 (ZMod N) (u N) = 1 := by
  obtain ⟨d, d1, d2, d3, -, -, i⟩ := (w648164 D K c).2.2.2.2.2.2.1
  obtain ⟨v, w573381⟩ : ∃ v : ℕ → w427199 D.n ℤ, ∀ N, w277309 (ZMod N) (v N) = (w277309 (ZMod N) (u N))⁻¹ :=
    ⟨fun N => (w277309 (ZMod N) (u N))⁻¹.map (Function.surjInv ZMod.intCast_surjective), fun N => Matrix.ext fun _ _ => Function.surjInv_eq _ _⟩
  have e : ∀ N, 0 < N → w277309 (ZMod N) (v N) * w277309 (ZMod N) (u N) = 1 := fun N a => by rw [w573381, nonsing_inv_mul _ (h.wr N a).1.1]
  refine ⟨d, v, d1, d2, d3, ⟨d1 ▸ c.σ.symm_apply_eq.2 h.fix.symm, fun j => (i _ _ _).1 (h.w403562 j), w545402.2 (by
    rw [w573381, w545402.1 h.one, map_one, inv_one]), fun N N' a b => w545402.2 (by
      rw [w573381, w545402.1 (h.co N N' a b)]
      exact inv_eq_left_inv ((map_mul _ _ _).symm.trans ((v105279 b ((map_mul _ _ _).trans ((e N' a).trans (map_one _).symm))).trans
        (map_one _)))), fun N a => w573381 N ▸ (h.wr N a).v308409, fun N a b => ?_⟩, e⟩
  obtain ⟨A, l1, w079641⟩ := h.w265582 N a b
  have k : ∀ γ ∈ D.w499190 3, ∀ β, w287700 K Y c N (u N) A γ β → w287700 K Y d N (v N) (A⁻¹.map d.σ) β γ := fun γ m β r =>
    have t : w062698 K Y d N A β 1 γ := fun j => (i _ _ _).1 (r.2 j)
    ⟨(w412582 (h.wr N a).1).mul_right_cancel (by rw [mul_assoc, ← r.1, ← mul_assoc, mul_assoc _ (w277309 (ZMod N) (v N)), e N a, one_mul, mul_one]),
      (t.w512079 cn w648164 it w537118 a b m).2 _ _ t⟩
  exact ⟨_, fun β m => (w079641 β m).imp fun γ r => ⟨r.1, k γ r.1 β r.2⟩, fun γ m => (l1 γ m).imp fun β r => ⟨r.1, k γ m β r.2⟩⟩
omit cn it w537118 in
theorem w704268.mul (h : w704268 K Y ζ c u) (h' : w704268 K Y ζ d v) (e : d.y = c.y') : ∃ b, b.σ = c.σ.trans d.σ ∧ b.y = c.y ∧ b.y' = d.y' ∧
    w704268 K Y ζ b fun N => v N * u N := by
  obtain ⟨b, w747348, w583709, w462446, -, -, -, i⟩ := (w648164 D K c).2.2.2.2.2.2.2.1 d e
  refine ⟨b, w747348, w583709, w462446, by rw [w747348, RingEquiv.trans_apply, h.fix, h'.fix], fun j => i _ _ _ _ (h.w403562 j) (h'.w403562 j), w545402.2 (by
    rw [map_mul, w545402.1 h.one, w545402.1 h'.one, ← map_mul, mul_one]), fun N N' a b => w545402.2 (by
      rw [map_mul, map_mul, w545402.1 (h.co N N' a b), w545402.1 (h'.co N N' a b)]), fun N a => by
      rw [map_mul]; exact (h'.wr N a).mul (h.wr N a), fun N a n => ?_⟩
  obtain ⟨A, l1, w079641⟩ := h.w265582 N a n
  obtain ⟨A', m1, w066881⟩ := h'.w265582 N a n
  have k : ∀ γ β δ, w287700 K Y c N (u N) A γ β → w287700 K Y d N (v N) A' β δ → w287700 K Y b N (v N * u N) (A.map d.σ * A') γ δ := fun γ β δ r s =>
    ⟨by rw [map_mul, mul_assoc, r.1, ← mul_assoc, s.1, mul_assoc], fun j => i _ _ _ _ (r.2 j) (by
      have := s.2.mul w648164 A j
      rwa [mul_one] at this)⟩
  exact ⟨_, fun γ m => (l1 γ m).elim fun β r => (m1 β r.1).imp fun δ s => ⟨s.1, k _ _ _ r.2 s.2⟩,
    fun δ m => (w066881 δ m).elim fun β s => (w079641 β s.1).imp fun γ r => ⟨r.1, k _ _ _ r.2 s.2⟩⟩
include w040329 in
theorem mk_one (el : w159209) (c : w773707 D) (h : δ ∈ D.w499190 3) (hy : y ∈ D.X) (e : ∀ N, 0 < N → w217210 N (u N) δ.1) :
    ∃ d : w773707 D, d.σ = .refl ℂ ∧ d.y = y ∧ d.y' = v089970 δ y ∧ w704268 K Y ζ d u := by
  obtain ⟨d, d1, d2, d3, -, -, w485701⟩ := w497653.v122109 (K := K) w648164 c (w611667 (w206181 h)).1 hy ((w611667 (w206181 h)).2.2 y hy)
  have j : ∀ w, ∀ f ∈ D.w414667, ∀ g, (∀ x ∈ D.X, g x = w964983.v276258 D δ w f x) → K.J d w g f := fun w f m g k =>
    w485701 w f ((it D f).1.1 m.1 _ (w893910 (w206181 h) hy)) g (eventually_nhdsWithin_of_forall fun x hx => by
      rw [k x hx, w367446, Ab.w113744 K w040329 h hx, w964983.v276258])
  have b := (Y.bs 3 three_pos dvd_rfl).2.2.2.1
  refine ⟨d, d1, d2, d3, d1 ▸ rfl, fun i => j _ _ (b i).1 _ fun x m => (w359074 cn (b i) h m).symm,
    w545402.2 ((w545402.1 (e 3 three_pos)).trans ((w751940 h).trans (map_one _).symm)), fun N N' a b => w545402.2
      ((w545402.1 (e N (Nat.pos_of_dvd_of_pos b a))).trans (v105279 b (w545402.1 (e N' a))).symm),
    fun N a => w545402.1 (e N a) ▸ w840399 el h, fun N a n => ?_⟩
  obtain ⟨A, hA⟩ := v152324 a n (w357546 (Y := Y) w537118 a n (inv_mem h) 1)
  have k : ∀ β ∈ D.w499190 3, w287700 K Y d N (u N) A (δ⁻¹ * (β * δ)) β := fun β m => ⟨by
    rw [w545402.1 (e N a), ← map_mul, ← map_mul, ← Units.val_mul, mul_inv_cancel_left, Units.val_mul], fun i =>
      j _ _ (w357546 w537118 a n m A i).1 _ fun x hx => by
        have q := w893910 (w206181 (mul_mem m h)) hx
        rw [w016286 cn h hx, w944693 cn (mul_mem m h) hx, mulVec_smul, funext (hA _ q), ← w178256 cn a n (one_mem _) q, ← mulVec_smul,
          ← w944693 cn (mul_mem m h) hx, one_mul]⟩
  refine ⟨A, fun γ m => ⟨_, mul_mem (mul_mem h m) (inv_mem h), ?_⟩, fun β m => ⟨_, mul_mem (inv_mem h) (mul_mem m h), k β m⟩⟩
  have := k _ (mul_mem (mul_mem h m) (inv_mem h))
  rwa [inv_mul_cancel_right, inv_mul_cancel_left] at this

end w581521.w240050.w707307.w857949
