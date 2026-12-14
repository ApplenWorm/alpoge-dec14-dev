import P.M45823
import P.M80438
import P.M42782
import P.M87061
import P.M97992
import P.M79898

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w399838.M.w038706
open w581521 w581521.w397618 w581521.w397618.w534253 w581521.w397618.w858269 w581521.w934757 w581521.v169275 MvPolynomial Set Function Matrix w060607
open Algebra (adjoin subset_adjoin adjoin_le)
open Fintype (card)
variable {T : w534253} (m : T.w558391) {V : ValuationSubring ℂ} {K : IntermediateField ℚ ℂ} {B b : ℕ}

theorem hom (t : Finset (m.κ →₀ ℕ)) (c : (m.κ →₀ ℕ) → w340002) (n : ℕ) (h : ∑ d ∈ t, c d • d.prod (fun i n => m.z i ^ n) = 0) :
    ∑ d ∈ t with d.degree = n, c d • d.prod (fun i n => m.z i ^ n) = 0 := by
  have g : ∀ d : m.κ →₀ ℕ, T.v593690 d.degree (d.prod fun i n => m.z i ^ n) := fun d s x => by
    have : ∀ i, T.ev (s • x) (m.z i) = s.1 ^ 1 * T.ev x (m.z i) := fun i => m.w617143 i s x
    simp only [Finsupp.prod, map_prod, map_pow, this, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, pow_one]
    rfl
  have := congrArg (fun f => (T.w868153 f).coeff n) h
  simp only [map_sum, map_smul, fun d => w929262 (g d), Polynomial.finsetSum_coeff, Polynomial.coeff_smul,
    Polynomial.coeff_monomial, map_zero, Polynomial.coeff_zero, smul_ite, smul_zero] at this
  rwa [Finset.sum_filter]
theorem w397363 : IsField (w634662 ⊤ K) := ⟨exists_pair_ne _, mul_comm, fun {b} n => ⟨⟨b.1⁻¹, trivial, K.inv_mem b.2.2⟩,
  Subtype.ext (mul_inv_cancel₀ fun z => n (Subtype.ext z))⟩⟩
theorem w309973 (h : w878712 (w634662 ⊤ K) m.z) (f : FiniteDimensional ℚ K) : m.v282432 K := ⟨f, fun _ u => h.v777704 w397363 fun f v => (w884758 _ f).1 (u v)⟩
theorem v958399 (a : w340002) (u : a ∈ w634662 ⊤ K) : a ∈ w634662 V K ∨ a⁻¹ ∈ w634662 V K :=
  (V.mem_or_inv_mem a).imp (fun h => ⟨h, u.2⟩) fun h => ⟨h, K.inv_mem u.2⟩
theorem v099498 (h : w878712 (w634662 ⊤ K) m.z) : ∃ S, LinearIndepOn w340002 id S ∧ ∀ K', K ≤ K' → ∀ f, f ∈ m.A V K' ↔ f ∈ Submodule.span (T.w220534 V K') S :=
  (w187008 (O := w634662 V ⊤) (fun a => v958399 a ⟨trivial, trivial⟩) h w397363 (hom m)).imp fun S u => ⟨u.1, fun K' l f =>
    (w884758 _ f).trans ((u.2 (w634662 V K') (fun _ a => ⟨a.1.1, l a.2.2⟩) f).trans (w395834 _ S f).symm)⟩
theorem w614366 {r : ℕ} (π : Matrix (Fin r) m.κ ℤ) (a : Fin r) : (π.map (Int.cast : ℤ → T.R) *ᵥ m.z) a = ∑ i, π a i • m.z i :=
  Finset.sum_congr rfl fun _ _ => (zsmul_eq_mul _ _).symm
theorem w828794 {S : Type} [CommRing S] (a : S) (i : ℕ) :
    (Polynomial.X + Polynomial.C a).coeff (i + 1) = ((if i = 0 then 1 else 0 : ℤ) : S) := by
  rcases i <;> simp [Polynomial.coeff_X]
theorem w151099 {a : ℕ} (l : 1 ≤ a) {f f' : T.R} (p : w467740 m a f') (e : f + f' = 0) : v785579 m a f := by
  refine ⟨Polynomial.X + Polynomial.C f', Polynomial.monic_X_add_C _, (Polynomial.natDegree_X_add_C _).trans_le l, fun i => ?_,
    by rwa [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]⟩
  rcases i with _ | i
  · rwa [Polynomial.coeff_add, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, zero_add]
  · have : w123946 a ((if i = 0 then 1 else 0 : ℤ) : w340002) := w511838 (by rw [abs_le]; split_ifs <;> omega) l
    exact ⟨C _, w016089 (σ := m.κ) this, by rw [w828794, aeval_C, map_intCast]⟩
theorem w533019 (o : w524132 B) (n : card m.κ ≤ B) {c : m.κ → ℤ} (h : ∀ i, |c i| ≤ B) : v785579 m (A 1 B) (∑ i, c i • m.z i) :=
  w151099 m (w693945.w220534 o (by omega)) (w084998 (k := w340002) o n m.z (c := fun i => -c i) fun i => (abs_neg _).trans_le (h i))
    (Finset.sum_add_distrib.symm.trans (Finset.sum_eq_zero fun i _ => by rw [neg_smul, add_neg_cancel]))

theorem w113447 (val : ∀ K, ValuationRing (w634662 V K)) {r : ℕ} {x : Fin r → T.R} {y : T.R} (o : w524132 B) (n : card m.κ ≤ B) (n' : r ≤ B)
    (w579066 : ∀ o : Option _, ∃ c : m.κ → ℤ, (∀ i, |c i| ≤ B) ∧ o.elim y x = ∑ i, c i • m.z i) (w838305 : AlgebraicIndependent w340002 x)
    (hs : ∀ i, Polynomial.aeval y (minpoly (adjoin w340002 (range x)) y).derivative * m.z i ∈ adjoin (adjoin w340002 (range x)) {y})
    (q : Option m.κ → Polynomial (MvPolynomial (Fin r) w340002)) (hq : ∀ o, (q o).Monic ∧ Irreducible (q o) ∧ (q o).natDegree ≤ B ∧
      (∀ i, v071449 B ((q o).coeff i)) ∧ (q o).eval₂ (aeval x : _ →ₐ[w340002] T.R) (o.elim y m.z) = 0)
    (w635076 : w878712 (w634662 ⊤ K) m.z) (l : A 9 B ≤ b) (al : ∀ c, w123946 b c → c ∈ w634662 V K) (row : w230929 (w634662 V ⊤) b)
    (lin : ∀ P : MvPolynomial m.κ (w634662 V ⊤), v071449 b (map (w634662 V ⊤).subtype P) → ∀ c ∈ adjoin w340002 (range m.z),
      aeval m.z P * c ∈ adjoin (w634662 V ⊤) (range m.z) → ∃ c' ∈ adjoin (w634662 V ⊤) (range m.z), aeval m.z P * c' = aeval m.z P * c)
    {x₀ : T.X} (w344779 : m.w300491 V x₀) : (m.v657442 V ⊤).IsPrime ∧
      let A₀ := Subring.closure ((T.w220534 V K : Set T.R) ∪ range x)
      (∀ i, IsIntegral A₀ (m.z i)) ∧ ∀ D : m.A V ⊤, D.1 = Polynomial.aeval y (minpoly A₀ y).derivative →
        D ∉ m.v657442 V ⊤ ∧ ∀ i, D.1 * m.z i ∈ adjoin A₀ {y} := by
  generalize hD : Polynomial.aeval y (minpoly (adjoin w340002 (range x)) y).derivative = D at hs
  obtain ⟨w087246, w168633, w914363, qs, w358612⟩ := hq none
  obtain ⟨w862949, hk, D1, w109557, e2⟩ := v182749 w838305 w087246 w168633 w358612 hD.symm
  have w962180 : card (Fin r) ≤ B := (Fintype.card_fin r).trans_le n'
  have no : card (Option (Fin r)) ≤ A 1 B := Fintype.card_option.trans_le (w693945.ad (j := 0) o w962180 (w693945.w220534 o (by omega)))
  have p1 := w845004 (w693945.w641148 (j := 1) o) (w693945.v381367 (Polynomial.natDegree_derivative_le _ |>.trans (Nat.sub_le _ _) |>.trans w914363)) (w501259 o w962180 w914363 qs)
  rw [w693945.w400815] at p1
  have w247127 : ∀ (O : Subring w340002) (o : Option _), o.elim y x ∈ adjoin O (range m.z) := fun O o => (w579066 o).elim fun c u =>
    u.2 ▸ sum_mem fun i _ => zsmul_mem (subset_adjoin (mem_range_self i)) _
  have D2 : ∀ O, w634662 V K ≤ O → D ∈ adjoin O (range fun o : Option _ => o.elim y x) := fun O u =>
    D1 ▸ w499718 _ fun d => u (al _ (w758391 (p1.2 d) ((w693945.up le_rfl).trans l)))
  obtain ⟨n1, w570428, w074350⟩ := w853816 (O := w634662 V K) w838305 q (fun o => (hq o).1)
    (fun o i d => al _ (w758391 (((hq o).2.2.2.1 i).2 d) ((w693945.v381367 le_rfl).trans l))) (fun o => (hq o).2.2.2.2) w862949 hD.symm w109557 v958399
    (fun i => w635076.v105279 w397363 (w247127 _) (mul_mem (adjoin_le (range_subset_iff.2 (w247127 _)) (D2 _ fun _ a => ⟨trivial, a.2⟩))
      (subset_adjoin (mem_range_self i))) (e2 _ (hs i))) _ (w884758 _)
  have w741901 : ∀ c, w123946 b c → c ∈ w634662 V ⊤ := fun c u => ⟨(al c u).1, trivial⟩
  obtain ⟨ν, v1, v2, v3⟩ := w475097 (w693945.w641148 (j := 1) o) no (w845004 o w914363 qs) ((MulEquiv.irreducible_iff (optionEquivLeft w340002 (Fin r)).symm).2 w168633)
    (fun c u => w741901 c (w758391 u ((w693945.up le_rfl).trans l))) (w693945.w400815.trans_le l) row
  choose c c1 c2 using w579066
  choose P w047994 w260135 using fun a => w084998 (k := w340002) o n m.z (c1 a)
  have p2 := w172116 (w012922 (w693945.v381367 n) (w693945.up no) (w693945.w220534 o (by omega)) (fun a => w172116 (w047994 a) (w693945.up le_rfl)) p1) ((w693945.up (w411932 o 2)).trans l)
  obtain ⟨Q, hQ⟩ := lift fun d => w741901 _ (p2.2 d)
  have w033410 : aeval m.z Q = D := by
    rw [← w191094, hQ, aeval_bind₁, ← D1]
    exact congrArg (aeval · _) (funext fun a => ((c2 a).trans (w260135 a)).symm)
  have w510753 := v675756 (𝔪 := w382937 V) w109557 (w033410 ▸ lin Q (hQ ▸ p2))
  have n0 : (1 : T.R) ∉ w382937 V • (adjoin (w634662 V ⊤) (range m.z)).toSubmodule := fun t => by
    obtain ⟨c, u, f, v, e⟩ := v122109 t
    have a : T.ev x₀ f ∈ V := (Subring.closure_le (t := V.toSubring.comap (T.ev x₀ : T.R →+* ℂ))).2 (by
      rintro _ (⟨c, u, rfl⟩ | ⟨i, rfl⟩)
      exacts [(congrArg (· ∈ V) ((T.ev x₀).commutes c)).mpr u.1, w344779.1 i]) ((w884758 _ f).2 v)
    have := congrArg (fun f => V.valuation (T.ev x₀ f)) (show 1 = c.1 • f from e)
    simp only [map_one, Algebra.smul_def, map_mul, AlgHom.commutes] at this
    exact (mul_lt_one_of_nonneg_of_lt_one_left zero_le (w753130.1 u) ((V.valuation_le_one_iff _).2 a)).ne' this
  refine ⟨⟨fun t => n0 ((w094216 m (a := 1)).1 (t.ge trivial)), fun {a a'} u => (w844389 _ (fun f => ⟨fun e => v3 f ((hk _).1
    ((w191094 _ _ f).trans e)), fun e => (w191094 _ _ f).symm.trans ((hk _).2 (v1 ▸ map_dvd _ e))⟩) w468822 v2 w510753
    (D2 _ fun _ a => ⟨a.1, trivial⟩) (w247127 _) (fun i => ?_) ((w884758 _ _).1 a.2) ((w884758 _ _).1 a'.2) ((w094216 m).1 u)).imp
      (w094216 m).2 (w094216 m).2⟩, n1, fun D' d => ?_⟩
  · have u := w074350 i
    generalize D * m.z i = f at u
    induction u using Algebra.adjoin_induction with
    | mem _ u => exact subset_adjoin ⟨none, u.symm⟩
    | algebraMap a =>
      exact (Subring.closure_le (t := (adjoin (w634662 V ⊤) _).toSubring)).2 (by
        rintro _ (⟨c, u, rfl⟩ | ⟨i, rfl⟩)
        exacts [(adjoin (w634662 V ⊤) _).algebraMap_mem ⟨c, u.1, trivial⟩, subset_adjoin (R := w634662 V ⊤) ⟨some i, rfl⟩]) a.2
    | add _ _ _ _ u v => exact add_mem u v
    | mul _ _ _ _ u v => exact mul_mem u v
  · rw [← w570428] at d
    exact ⟨fun t => n0 (w510753 1 (one_mem _) (by rw [mul_one, ← d]; exact (w094216 m).1 t)), d ▸ w074350⟩

theorem w768951 {π : Matrix (Fin (T.n + 1)) m.κ ℤ} {s : m.κ → ℤ} {x : Fin (T.n + 1) → T.R} (hx : x = π.map (Int.cast : ℤ → T.R) *ᵥ m.z)
    (w465623 : AlgebraicIndependent w340002 x) (w862646 : ∀ i, IsIntegral (adjoin w340002 (range x)) (m.z i)) : ∃ D,
      T.v593690 ((minpoly (adjoin w340002 (range x)) (∑ i, s i • m.z i)).natDegree - 1) D ∧ ∀ K V p, m.w767388 V K π s p →
      ∀ (κ : Type) [Field κ] (r : m.A V ⊤ →+* κ), v169275.w583508 r → ∃ D' : m.A V ⊤, D'.1 = D ∧ r D' ≠ 0 ∧ ∀ j b, w861256 r j b → r.IsIntegralElem b →
        ∃ a : m.A V ⊤, T.v593690 ((minpoly (adjoin w340002 (range x)) (∑ i, s i • m.z i)).natDegree - 1 + j) a.1 ∧ r D' * b = r a := by
  subst hx
  have := IsIntegrallyClosed.of_equiv w465623.aevalEquiv.toRingEquiv
  have hD := w189078.hom (π.map (Int.cast : ℤ → T.R) *ᵥ m.z) (fun i => w189078.w546397 _ _ fun j _ => w189078.w225023 (π i j) (m.w617143 j)) (∑ i, s i • m.z i)
    (w189078.w546397 _ _ fun j _ => zsmul_eq_mul (m.z j) (s j) ▸ w189078.w225023 (s j) (m.w617143 j)) (IsIntegral.sum _ fun i _ => (w862646 i).zsmul _)
  refine ⟨_, hD, fun K V p g κ _ r hr => ?_⟩
  obtain ⟨D', a, a', c⟩ := w189078.v892529 (π.map (Int.cast : ℤ → T.R) *ᵥ m.z)
    (fun i => sum_mem fun j _ => mul_mem (intCast_mem _ (π i j)) (m.w643224 V j))
    ⟨_, sum_mem fun i _ => zsmul_mem (m.w643224 V i) (s i)⟩ w465623 _ (fun S c z => Subring.closure_le.2 (by
      rintro _ (⟨b, a, rfl⟩ | ⟨i, rfl⟩); exacts [c b a.1, z i])) g.w853816.2.1 (IsIntegral.sum _ fun i _ => (g.w853816.2.1 i).zsmul _)
    g.w853816.2.2 r hr
  exact ⟨D', a, a', fun j b u v => (c b v).elim (w057018 m V r hr _ D' (a ▸ hD) j b u)⟩

theorem w523585 (R : ℕ) (E : Finset T.R) (h : ∀ f ∈ E, v785579 m R f) :
    ∃ A, w243304.v080436 m A ∧ (∀ f ∈ E, f ∈ T.v062926 A) ∧ A.relIndex m.Γ ∣ R.factorial ^ E.card := by
  classical
  choose Q w087246 w105579 w358612 w862949 using fun f : E => h f f.2
  have r : ∀ f a, a ∈ (Q f).roots.toFinset ↔ (Q f).eval a = 0 := fun f a =>
    Multiset.mem_toFinset.trans (Polynomial.mem_roots (w087246 f).ne_zero)
  have fx : ∀ f (g : m.Γ) a, (Q f).eval a = 0 → (Q f).eval (T.ρ g a) = 0 := fun f g a u => by
    have e : (Q f).map (T.ρ g : T.R →+* T.R) = Q f := Polynomial.ext fun i => (Polynomial.coeff_map _ i).trans
      ((m.full _).2 ((w358612 f i).elim fun P u => w471619.2 ⟨P, u.2.symm⟩) g g.2)
    have := Polynomial.eval₂_at_apply (p := Q f) (T.ρ g : T.R →+* T.R) a
    rwa [← Polynomial.eval_map, e, u, map_zero] at this
  let act : ∀ f, MulAction m.Γ (Q f).roots.toFinset := fun f =>
    { smul g a := ⟨T.ρ g a, (r f _).2 (fx f g _ ((r f _).1 a.2))⟩
      one_smul a := Subtype.ext (DFunLike.congr_fun (map_one T.ρ) a.1)
      mul_smul g g' a := Subtype.ext (w735624 g.1 g'.1 a.1) }
  let φ := Pi.monoidHom fun f => MulAction.toPermHom m.Γ (Q f).roots.toFinset
  have k : (φ.ker.map m.Γ.subtype).subgroupOf m.Γ = φ.ker := Subgroup.comap_map_eq_self_of_injective Subtype.val_injective _
  obtain ⟨C, c1, c2, w915672⟩ : ∃ C ∈ T.Op, C ≤ m.Γ ∧ ∀ a ∈ Finset.univ.biUnion fun f => (Q f).roots.toFinset, a ∈ T.v062926 C := by
    generalize (Finset.univ.biUnion fun f => (Q f).roots.toFinset) = s
    induction s using Finset.induction_on with
    | empty => exact ⟨_, m.op.1, le_rfl, by simp⟩
    | insert a s _ ih =>
      obtain ⟨C, c1, c2, w915672⟩ := ih
      obtain ⟨C', d1, d2⟩ := T.w955998 a
      exact ⟨C ⊓ C', (T.up C c1).2.1 _ d1, inf_le_left.trans c2, (Finset.forall_mem_insert _ _ _).2
        ⟨fun g u => d2 g u.2, fun a v g u => w915672 a v g u.1⟩⟩
  refine ⟨φ.ker.map m.Γ.subtype, ⟨(T.up C c1).1 _ fun g u => ⟨⟨g, c2 u⟩, funext fun f => Equiv.ext fun a => Subtype.ext
    (w915672 a.1 (Finset.mem_biUnion.2 ⟨f, Finset.mem_univ f, a.2⟩) g u), rfl⟩, Subgroup.map_subtype_le _, k.symm ▸ inferInstance⟩, ?_, ?_⟩
  · rintro f u _ ⟨g, v, rfl⟩
    exact congrArg Subtype.val (DFunLike.congr_fun (congrFun v ⟨f, u⟩) ⟨f, (r ⟨f, u⟩ f).2 (w862949 ⟨f, u⟩)⟩)
  · rw [Subgroup.relIndex, k, Subgroup.index_ker, ← Fintype.card_coe E, ← Finset.card_univ, ← Finset.prod_const]
    refine (Subgroup.card_subgroup_dvd_card _).trans (Nat.card_pi.dvd.trans (Finset.prod_dvd_prod_of_dvd _ _ fun f _ => ?_))
    rw [Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_coe]
    exact Nat.factorial_dvd_factorial ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (w105579 f)))

theorem w499190 : w681056 := fun _ m => w523585 m

theorem w935966 {F : ℕ → ℕ} (g : w265480 F) (w853816 : w273120 F) (w758679 : w140729 F) (w658878 : w730034 F) (flt : v003300 F) (w001105 : w453791 F) : w536639 (w733626 F) := by
  classical
  intro T m R ms
  obtain ⟨π, x, s, ⟨x0, hx, w838305, w862646⟩, hs⟩ := w758679 T m R ms.1
  obtain ⟨w595371, -, ⟨x₀, r₀⟩, -⟩ := w853816 T m R ms.1
  obtain ⟨o, n, -, n', -⟩ := id ms.1
  have ch := g.v157470 o
  have w774495 : ∀ {a}, R ≤ a → w524132 a := fun l => o.trans l
  replace n' : T.n + 1 ≤ F R := (w693945.ad (j := 0) o n' (w693945.w220534 o (by omega))).trans g.w636913
  have sf : ∀ {c : m.κ → ℤ}, (∀ i, |c i| ≤ F R) → v785579 m (F (F R)) (∑ i, c i • m.z i) := fun h =>
    (w533019 m (w774495 ch.2.1) (by omega) h).up g.w636913
  choose q hq using fun a : Option m.κ => w658878 T m (F (F R)) ms.1.up x (a.elim (∑ i, s i • m.z i) m.z)
    (fun b => by rw [hx, w614366]; exact sf (x0 b)) w838305 w862646 (by
      rcases a with _ | i
      · exact sf fun i => (hs i).1
      · simpa [Pi.single_apply] using sf (c := Pi.single i 1) fun j => by
          rw [Pi.single_apply, abs_le]
          split_ifs <;> omega)
  obtain ⟨D, d1, d2⟩ := w768951 m (s := s) hx w838305 w862646
  refine ⟨π, s, _, D, ?_, d1, fun b l => ?_⟩
  · have := (hq none).2.2.1
    have := (congrArg Polynomial.natDegree (v182749 (y := ∑ i, s i • m.z i) w838305 (hq none).1 (hq none).2.1 (hq none).2.2.2.2 rfl).1).ge.trans
      Polynomial.natDegree_map_le
    omega
  have w635076 : w878712 (w634662 ⊤ (w976467 b)) m.z := w398810 w595371 fun P u d => ⟨trivial, w355405 (w399838.K.P.w174985 (algebraMap w340002 ℂ) (u.1.2 d))⟩
  refine ⟨w309973 m w635076 inferInstance, fun p hp t V v => ?_⟩
  have t' : F b < p := (g.w382937 1).trans_lt t
  have := g.m768693 b
  suffices G : m.w767388 V (w976467 b) π s p from ⟨G, d2 _ V p G⟩
  obtain ⟨w942729, gen, w368920⟩ := w321247.v392561 g w853816 flt ms p hp (show F (F (F R)) < p by omega) V v (w976467 b) (w838905 (show F (F R) ≤ b by omega))
  have ok := w321247.v014755 flt (b := F (F (F (F R)))) (w774495 (by omega)) (g.m768693 _) p hp (by omega) V v
  obtain ⟨ν, _, γ, c, u, e⟩ := w321247.w083519 (b := F R) fun P : MvPolynomial m.κ w340002 => aeval m.z P = 0
  rw [← w595371] at e
  replace c : 1 + card ν ≤ F (F R) := (w693945.ad (w774495 ch.2.1) (w693945.w220534 (w774495 ch.2.1) (by omega)) (c.trans (w693945.w857491 (w774495 ch.2.1)
    (w693945.ad (j := 0) (w774495 ch.2.1) le_rfl (w693945.w220534 (w774495 ch.2.1) (by omega))) (w693945.v381367 (by omega))))).trans g.w636913
  choose γ' e' using fun l => lift fun a => (ok ⊤ le_top).al _ (w758391 ((u l).1.2 a) (by omega))
  have w344779 := r₀.v749107 p hp (by omega) V v
  have z : ((F R : ℕ) : ℤ) ≤ F (F (F R)) := by omega
  obtain ⟨p1, p2⟩ := w113447 m (fun _ => w321247.val) (B := F (F (F R))) (w774495 (by omega)) (by omega) (by omega)
    (Option.rec ⟨s, fun i => (hs i).1.trans z, rfl⟩ fun a => ⟨π a, fun i => (x0 a i).trans z, (congrFun hx a).trans (w614366 m π a)⟩)
    w838305 (fun i => (hs i).2) q hq w635076 (g.le _) (ok _ w838905).al
    (fun σ ν _ _ M a b c x d e => ((ok ⊤ le_top).flt σ Unit ν (fun _ => M) a b (fun _ => c) x (fun _ => d) fun _ => e).imp
      fun _ h => h ())
    (fun P u' c' a w => by
      obtain ⟨y, w223984, y2⟩ := (ok ⊤ le_top).v957874 (by omega) (fun l => (e' l).symm ▸ w172116 (u l).1 (by omega)) ((funext e').symm ▸ e)
        (μ := Unit) (ρ := Unit) (fun _ _ => P) (by rw [Fintype.card_unit, one_mul]; omega) (by omega) (fun _ _ => u')
        (x := fun _ => c') (fun _ => a) fun _ => by simpa using w
      exact ⟨y (), w223984 (), by simpa using y2 ()⟩) w344779
  subst hx
  exact ⟨⟨v, ((w001105 b (w774495 (by omega))).1 p hp t' V v v).1⟩, p1, w942729, gen, ⟨x₀, w344779⟩, w368920, v099498 m w635076, w838305, p2⟩
end w399838.M.w038706
