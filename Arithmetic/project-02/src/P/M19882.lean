import P.M31453

noncomputable section
namespace w439130.v240138.w391727
open w563048.V IsLocalRing Polynomial IntermediateField Module
open scoped Classical Polynomial.Bivariate

section
variable {A B B' : Type} [CommRing A] [CommRing B] [CommRing B']

def w206100 (f : A →+* B) (x y : B) : A[X][Y] →+* B := eval₂RingHom (eval₂RingHom f x) y

theorem w299861 (g : B →+* B') (f : A →+* B) (x y : B) (G : A[X][Y]) :
    g (w206100 f x y G) = w206100 (g.comp f) (g x) (g y) G := by
  have : g.comp (w206100 f x y) = w206100 (g.comp f) (g x) (g y) := by ext <;> simp [w206100]
  exact congr($this G)

theorem w598604 (g : B →+* B') (f : A →+* B) (x y : B') (G : A[X][Y]) :
    w206100 g x y (G.map (mapRingHom f)) = w206100 (g.comp f) x y G := by
  have : (w206100 g x y).comp (mapRingHom (mapRingHom f)) = w206100 (g.comp f) x y := by ext <;> simp [w206100]
  exact congr($this G)

theorem w522657 [Algebra A B] (x y : B) (G : A[X][Y]) : aevalAeval x y G = w206100 (algebraMap A B) x y G := by
  have : (aevalAeval x y : A[X][Y] →ₐ[A] B).toRingHom = w206100 (algebraMap A B) x y := by ext <;> simp [w206100]
  exact congr($this G)

theorem w240831 [Algebra B B'] (f : A →+* B) (x y : B') (G : A[X][Y]) :
    aevalAeval x y (G.map (mapRingHom f)) = w206100 ((algebraMap B B').comp f) x y G := by rw [w522657, w598604]

theorem w497040 [Algebra A B] (x y : B) (G : A[X][Y]) :
    aevalAeval x y G = (G.map (aeval x : A[X] →ₐ[A] B).toRingHom).eval y := by
  rw [w522657, eval_map]; rfl

theorem w727731 (f : A →+* B) (S : Subring B) {x y : B} (hf : ∀ a, f a ∈ S) (hx : x ∈ S) (hy : y ∈ S) (G : A[X][Y]) :
    w206100 f x y G ∈ S := by
  have := w299861 S.subtype (f.codRestrict S hf) ⟨x, hx⟩ ⟨y, hy⟩ G
  exact (congrArg (· ∈ S) this).mp (Subtype.property _)

theorem v768555 (S : Subring A) (G : A[X][Y]) (h : ∀ i j, (G.coeff i).coeff j ∈ S) :
    ∃ G' : S[X][Y], G'.map (mapRingHom S.subtype) = G := by
  refine (mem_lifts G).1 ((lifts_iff_coeff_lifts G).2 fun i => ?_)
  exact (mem_lifts _).1 ((lifts_iff_coeff_lifts _).2 fun j => ⟨⟨_, h i j⟩, rfl⟩)

def w399664 (G : A[X][Y]) : A[X][Y] := G.sum fun n a => monomial n (derivative a)

theorem w065058 (G : A[X][Y]) (n : ℕ) : (w399664 G).coeff n = derivative (G.coeff n) := by
  simp only [w399664, sum, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', Polynomial.mem_support_iff]
  split_ifs with h
  · rfl
  · rw [not_not.1 h, derivative_zero]

theorem w716216 (f : A →+* B) (G : A[X][Y]) : w399664 (G.map (mapRingHom f)) = (w399664 G).map (mapRingHom f) := by
  ext1 n; simp [w065058, derivative_map]

theorem w889424 (G H : A[X][Y]) : w399664 (G * H) = w399664 G * H + G * w399664 H := by
  ext1 n; simp [w065058, coeff_mul, Finset.sum_add_distrib]

theorem w739596 (G H : A[X][Y]) : w399664 (G + H) = w399664 G + w399664 H := by ext1 n; simp [w065058]

theorem w911305 (G H : A[X][Y]) : w399664 (G - H) = w399664 G - w399664 H := by ext1 n; simp [w065058]

theorem w952766 (p : A[X]) : w399664 (C p) = C (derivative p) := by
  ext1 n; simp only [w065058, coeff_C]; split_ifs <;> simp

theorem w285050 : w399664 (Y : A[X][Y]) = 0 := by
  ext1 n; simp only [w065058, coeff_X]; split_ifs <;> simp

end

theorem w414807 {F : Type} [Field F] (U : ValuationSubring F) {p : F[X]} {z : F} (h0 : p ≠ 0) (h : ∀ i, p.coeff i ∈ U)
    (hl : p.leadingCoeff⁻¹ ∈ U) (hz : p.eval z = 0) : z ∈ U := by
  have m := monic_mul_leadingCoeff_inv h0
  obtain ⟨q, e, -, hq⟩ := lifts_and_degree_eq_and_monic (f := algebraMap U F)
    ((lifts_iff_coeff_lifts _).2 fun i => ⟨⟨_, mul_mem (h i) hl⟩, by simp⟩) m
  obtain ⟨w, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (R := U) (K := F) (x := z)
    ⟨q, hq, by rw [← eval_map, e]; simp [hz]⟩
  exact w.2

variable {K L : Type} [Field K] [Field L] [Algebra K L] {x y : L}

theorem w846154 (G : K[X][Y]) : v608009 G = w399664 G := rfl

def tov393366 (x : L) : K[X] →+* K⟮x⟯ := (aeval (AdjoinSimple.gen K x)).toRingHom

theorem w904811 (p : K[X]) : algebraMap K⟮x⟯ L (tov393366 x p) = aeval x p :=
  (aeval_algebraMap_apply L (AdjoinSimple.gen K x) p).symm

theorem w866422 (h : Transcendental K x) : Function.Injective (tov393366 (K := K) x) := fun a b e =>
  transcendental_iff_injective.1 h (by rw [← w904811, ← w904811, e])

theorem w432504 (G : K[X][Y]) : aeval y (G.map (tov393366 x)) = aevalAeval x y G := by
  rw [w497040, aeval_def, eval₂_map, eval_map]
  congr 1
  exact RingHom.ext w904811

theorem w333897 (h : K⟮x, y⟯ = ⊤) : K⟮x⟯⟮y⟯ = ⊤ :=
  restrictScalars_injective K (by rw [adjoin_simple_adjoin_simple, h, restrictScalars_top])

theorem v259755 (top : K⟮x, y⟯ = ⊤) (tr : Transcendental K x) {p : K[X][Y]} (h0 : p ≠ 0)
    (h : aevalAeval x y p = 0) : finrank K⟮x⟯ L ≤ p.natDegree := by
  have n : p.map (tov393366 x) ≠ 0 := (Polynomial.map_ne_zero_iff (w866422 tr)).2 h0
  have r : aeval y (p.map (tov393366 x)) = 0 := by rw [w432504, h]
  have i : IsIntegral K⟮x⟯ y := IsAlgebraic.isIntegral ⟨_, n, r⟩
  rw [← finrank_top', ← w333897 top, adjoin.finrank i, ← natDegree_map_eq_of_injective (w866422 tr) p]
  exact natDegree_le_natDegree (minpoly.degree_le_of_ne_zero _ _ n r)

theorem w959531 (top : K⟮x, y⟯ = ⊤) (tr : Transcendental K x) {G p : K[X][Y]} (m : G.Monic)
    (hd : G.natDegree = finrank K⟮x⟯ L) (hG : aevalAeval x y G = 0) (h : aevalAeval x y p = 0) : G ∣ p := by
  rw [← modByMonic_eq_zero_iff_dvd m]
  by_contra n
  have r : aevalAeval x y (p %ₘ G) = 0 := by
    rw [modByMonic_eq_sub_mul_div, map_sub, map_mul, h, hG]; simp
  exact (natDegree_lt_natDegree n (degree_modByMonic_lt p m)).not_ge (hd ▸ v259755 top tr n r)

theorem w424925 [IsAlgClosed K] [w523590 K L] (tr : Transcendental K x) (y : L) :
    ∃ H : K[X][Y], H ≠ 0 ∧ aevalAeval x y H = 0 := by
  obtain ⟨_, _, _, _, e⟩ := w827145 tr
  have := w275895 tr
  obtain ⟨H, h0, h⟩ := (IsFractionRing.isAlgebraic_iff K[X] K⟮x⟯ L).2 (Algebra.IsAlgebraic.isAlgebraic y)
  refine ⟨H, h0, ?_⟩
  rw [w497040, eval_map, ← h, aeval_def]
  congr 1
  exact RingHom.ext fun p => (e p).symm

theorem w876982 [IsAlgClosed K] [w523590 K L] (tr : Transcendental K x) (Q : v921748 K L) (hx : Q.1 x ≤ 1) (hy : Q.1 y ≤ 1) :
    ∃ w, Q.1 w = 1 ∧ ∀ P : v921748 K L, P.1 x ≤ 1 → P.1 w ≤ 1 ∧ P.1 (w * y) ≤ 1 := by
  rcases eq_or_ne y 0 with rfl | w253539
  · exact ⟨1, by simp⟩
  obtain ⟨o, ho⟩ := w141057 (k := K) (t := x⁻¹) (fun c => tr (IsAlgebraic.inv_iff.1 c)) 0
  have ho' : 1 < o.1 x := by
    rw [map_zero, sub_zero, map_inv₀, inv_lt_one₀ ((Valuation.pos_iff _).2 (w856254 tr))] at ho; exact ho
  obtain ⟨N, -, hN⟩ := w053386 (k := K) (F := L)
  set D : w385141 K L := (N + (w269440 K y)⁻.degree) • v749107 o - (w269440 K y)⁻
  have hD : ∀ P : v921748 K L, P.1 x ≤ 1 → D P = - (P.v121985 y)⁻ := fun P hP => by
    have : o ≠ P := fun e => ho'.not_ge (e ▸ hP)
    simp [D, this, negPart_def, w042603]
  obtain ⟨w, hw, e⟩ := hN D (by simp [D]) Q
  refine ⟨w, by rw [e, hD Q hx, negPart_eq_zero.2 ((Q.w866371 y).2 hy)]; rfl, fun P hP => ?_⟩
  have := w459524.1 hw P
  rw [hD P hP] at this
  refine ⟨this.trans ?_, ?_⟩
  · rw [← WithZero.exp_zero, WithZero.exp_le_exp]; simp
  · rw [map_mul, P.w719894 w253539]
    refine (mul_le_mul_left this _).trans ?_
    rw [← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_le_exp, negPart_def]
    omega

variable {W : ValuationSubring K} (V : v005280 L W)

theorem w426850 (hx : x ∈ V.V) (hy : y ∈ V.V) (G : W[X][Y]) : aevalAeval x y (G.map (mapRingHom W.subtype)) ∈ V.V ∧
    V.v040221 (aevalAeval x y (G.map (mapRingHom W.subtype))) =
      aevalAeval (V.v040221 x) (V.v040221 y) (G.map (mapRingHom (residue W))) := by
  have e : aevalAeval x y (G.map (mapRingHom W.subtype)) = (w206100 V.v926054 ⟨x, hx⟩ ⟨y, hy⟩ G : V.V) := by
    rw [w240831]; exact (w299861 V.V.subtype V.v926054 ⟨x, hx⟩ ⟨y, hy⟩ G).symm
  rw [e, V.w932263, w299861, w240831, V.w201312 hx, V.w201312 hy]
  exact ⟨Subtype.property _, rfl⟩

theorem w811162 (G : K[X][Y]) (h : ∀ i j, (G.coeff i).coeff j ∈ W) :
    ∃ G' : W[X][Y], G'.map (mapRingHom W.subtype) = G := v768555 W.toSubring G h

theorem w510790 {R : Subring K} {S : Subring L} (hc : ∀ a ∈ R, algebraMap K L a ∈ S) (hx : x ∈ S) (hy : y ∈ S)
    {G : K[X][Y]} (h : ∀ i j, (G.coeff i).coeff j ∈ R) : aevalAeval x y G ∈ S := by
  obtain ⟨G, rfl⟩ := v768555 R G h
  rw [w240831]
  exact w727731 _ S (fun a : R => hc a a.2) hx hy G

theorem v570682 (P : v921748 K L) (hx : P.1 x ≤ 1) (hy : P.1 y ≤ 1) (G : K[X][Y]) : P.1 (aevalAeval x y G) ≤ 1 :=
  w510790 (R := ⊤) (S := P.1.valuationSubring.toSubring) (fun a _ => w425345 P a) hx hy fun _ _ => trivial

theorem v393700 (a b : K) (p : K[X][Y]) :
    ∃ (c : K) (H H' : K[X][Y]), p = C (C c) + C (X - C a) * H + (Y - C (C b)) * H' := by
  obtain ⟨H', e'⟩ := X_sub_C_dvd_sub_C_eval (p := p) (a := C b)
  obtain ⟨H, e⟩ := X_sub_C_dvd_sub_C_eval (p := p.eval (C b)) (a := a)
  refine ⟨(p.eval (C b)).eval a, C H, H', ?_⟩
  rw [← e', ← C_mul, ← e, C_sub]; ring

theorem w528226 {R : Subring K} {U : ValuationSubring L} (hc : ∀ a ∈ R, algebraMap K L a ∈ U) (hx : x ∈ U) :
    w163803 R x ≤ U.toSubring := fun y hy => by
  have le : gen R {x} ≤ U.toSubring := w199476.2 ⟨hc, Set.singleton_subset_iff.2 hx⟩
  obtain ⟨p, m, hp⟩ := w832222.1 hy
  have m' := m.map (gen R {x}).subtype
  refine w414807 U m'.ne_zero (fun i => ?_) (by rw [m'.leadingCoeff, inv_one]; exact one_mem _) (by rwa [eval_map])
  rw [coeff_map]; exact le (Subtype.property _)

theorem w422261 {R : Subring K} : gen R {x} ≤ w163803 R x := fun y hy =>
  w832222.2 (isIntegral_algebraMap (x := (⟨y, hy⟩ : gen R {x})))

end w439130.v240138.w391727
