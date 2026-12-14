import P.M93594
import P.M67818
import P.M98117
import P.M42851
import P.M13423

set_option autoImplicit false
noncomputable section
namespace w581521.w438664.w806956
open Matrix w581521.w380013 w581521.w380013.w990750 w581521.w380013.w559729 w581521.w380013.K Filter
open w581521.w380013.A hiding w569586
open w933418 (w940399 v159054 v083616)
variable {D : w063846} {C : D.v410370} {n p d : ℕ} {α : w427199 D.n ℚ}

theorem v236714 {A B : w427199 n ℚ} (h : ∀ a, B *ᵥ a = 0 → A *ᵥ a = 0) : ∃ X, A = X * B := by
  obtain ⟨s, hs⟩ := B.mulVecLin.rangeRestrict.exists_rightInverse_of_surjective B.mulVecLin.range_rangeRestrict
  obtain ⟨g, hg⟩ := s.exists_extend
  refine ⟨A * LinearMap.toMatrix' g, mulVec_injective (funext fun v => ?_)⟩
  rw [← mulVec_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, ← sub_eq_zero, ← mulVec_sub]
  refine h _ ?_
  rw [mulVec_sub, sub_eq_zero]
  exact ((congrArg (B *ᵥ ·) (LinearMap.congr_fun hg ⟨_, v, rfl⟩)).trans (congrArg Subtype.val (LinearMap.congr_fun hs ⟨_, v, rfl⟩))).symm
theorem w863670 {R : Type} [CommRing R] (φ : ℚ →+* R) {X θ : w427199 n ℚ} (h : θ ∈ Algebra.adjoin ℚ {X}) {M : w427199 n R}
    (c : Commute M (φ.mapMatrix X)) : Commute M (φ.mapMatrix θ) := by
  induction h using Algebra.adjoin_induction with
  | mem _ h => exact h ▸ c
  | algebraMap q => exact (show φ.mapMatrix (algebraMap ℚ (w427199 n ℚ) q) = scalar (Fin n) (φ q) from diagonal_map (map_zero φ)) ▸
      (scalar_commute _ (Commute.all _) M).symm
  | add _ _ _ _ a b => rw [map_add]; exact a.add_right b
  | mul _ _ _ _ a b => rw [map_mul]; exact a.mul_right b
theorem w285142 (h : w940399 D D d α) (m : ℕ) : w940399 D D (d ^ m) (α ^ m) := by
  induction m with
  | zero => simpa using w150567
  | succ m ih => rw [pow_succ, pow_succ]; exact w138600 ih h
theorem w106151 {s : w681938} {E : w196953 s D} {y} : v071449 s E 0 y ↔ y ∈ D.X ∧ w933418.Frame s.s y E := by
  rw [v071449, neg_zero, show ex s.H (0 : w295602 s.s.N ℂ) = 1 by simp [ex, L.w611040], Matrix.one_mul]
section
variable [Fact p.Prime] {e : w579524 D C p} {P : w300491 e} {b : w427199 e.s.N e.K} {γ : w427199 D.n (w119390 p)}
theorem w851189 {c x k} (u : w588642 P c x k) (g : w427199 e.s.N ℂ) : w588642 (⟨P.y, P.a, g * P.E⟩ : w300491 e) c x (g * k) :=
  let ⟨_, _, _, ⟨d, c, α, w, a, b, f⟩, k, o⟩ := w506488 u
  w373776 u.1 ⟨d, c, α, w, a, b, by rw [← f]; simp only [Matrix.mul_assoc]⟩ k o
theorem w052674 (E : w199358 e) (h : w053045 P b γ) : w925012 P 1 ∧ w765278 3 1 P P.y P.E := by
  obtain ⟨a, ⟨h, m, -, f, -, c, x, u, -⟩, -⟩ := h
  obtain ⟨j, w630743, rfl⟩ := E.w942977.1 m
  exact ⟨⟨isUnit_one, c, _, j.map e.ι, (w179757 (E.v905798 (.id _) w630743).1 _).1, fun i k l => Subtype.ext (congrArg Subtype.val (f i k l) :),
    by rwa [one_mul]⟩, w932978, 1, w932978, by rw [one_mul, ← a]; exact w307845⟩
end
variable (ty : w090124) (nat : w670887) (w656176 : w366161) (fb : w920562) (w109143 : w476069.w781405) (w644784 : w460388) (red : w380013.w883958)

include ty nat w656176 fb w109143 w644784 red in
theorem w142938 (w230358 : w673385) (w857745 : w260610) (rat : w275580) (pos : w184742) : w166568 := fun D C g s => by
  obtain ⟨c1, c0, h1⟩ := w568829 ty nat w656176 fb w109143 w644784 red D C g s
  obtain ⟨c, cp, h2⟩ := w857745 D C g s
  obtain ⟨w915672, -, h3⟩ := rat D C g s
  obtain ⟨w905775, -, h4⟩ := pos D C g s
  refine ⟨c1 + c + w915672 + w905775, by omega, fun p _ e q l P b γ η j t bs pp hd fx a => ?_⟩
  have E := h1 p e q (by omega)
  obtain ⟨-, r1, r2⟩ := h3 p e q (by omega) P b γ bs
  have f := ((h4 p e q (by omega)).2.2 P 1 (w052674 E bs).1).1 _ _ _ _ (w052674 E bs).2
  rw [inv_one, Matrix.one_mul, w106151] at f
  obtain ⟨θ, N, cN, hk, adj, ker⟩ := w230358 D p v387606 P.y f.1 t hd
  have gi := w904070 (p := p) θ c ▸ ((h2 p e q (by omega)).2 _ (w803180 hk)).2
  replace hk := w285142 hk c
  replace adj := pow_mem adj c
  obtain ⟨X, hX⟩ := v236714 (A := θ ^ c - 1) fun a h => by rw [sub_mulVec, (ker c cp a).2 h, one_mulVec, sub_self]
  obtain ⟨Y, hY⟩ := v236714 (B := θ ^ c - 1) fun a h => (ker c cp a).1 (by rwa [sub_mulVec, one_mulVec, sub_eq_zero] at h)
  generalize θ ^ c = θ at *
  have ty : v159054 θ P.y = P.y := by
    have := congrArg ((Rat.castHom ℝ).mapMatrix · *ᵥ P.y) hX
    rwa [map_mul, map_sub, map_one, sub_mulVec, one_mulVec, ← mulVec_mulVec, show (Rat.castHom ℝ).mapMatrix (ad D.L ℚ (w684624 t)) = _ from
      (L.w691207 _).symm, L.w605519, show ad D.L ℝ P.y *ᵥ _ = 0 from hd, neg_zero, mulVec_zero, sub_eq_zero] at this
  have ac : (Rat.castHom ℂ).mapMatrix (ad D.L ℚ (w684624 t)) = ad D.L ℂ fun i => (t i : ℂ) :=
    (B.w600122 _ _).trans (congrArg _ (funext fun _ => Rat.cast_intCast _))
  obtain ⟨S, s1, s2, -⟩ := B.w404988 (L.w084195 D.mem) e.hH.1.w825663 f.2.1 (e.hH.2.1 ▸ f.2.2.1)
  have w624511 : S * P.E * v083616 θ = v083616 θ * (S * P.E) := w863670 (Rat.castHom ℂ) adj (by
    rw [ac, Commute, SemiconjBy, ← Matrix.mul_assoc, s2, Matrix.mul_assoc, Matrix.mul_assoc, f.2.2.1, e.hH.2.1])
  replace hX := congrArg (Rat.castHom ℂ).mapMatrix hX
  replace hY := congrArg (Rat.castHom ℂ).mapMatrix hY
  rw [map_mul, map_sub, map_one, ac] at hX hY
  change _ = _ * (v083616 θ - 1) at hY
  have key : ∀ a, ad e.H.L ℂ (P.E *ᵥ fun i => (t i : ℂ)) *ᵥ a = 0 ↔ (P.E * v083616 θ * S) *ᵥ a = a := fun a => ⟨fun h => by
    rw [show v083616 θ = _ from eq_add_of_sub_eq hX, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, s1, Matrix.mul_assoc, Matrix.mul_assoc, s2]
    simp only [add_mulVec, ← mulVec_mulVec, h, mulVec_zero, zero_add, one_mulVec], fun h => by
    have : v083616 θ *ᵥ S *ᵥ a = S *ᵥ a := by
      conv_rhs => rw [← h, mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, w624511, Matrix.mul_assoc, Matrix.mul_assoc, s1,
        Matrix.mul_one, ← mulVec_mulVec]
    rw [← Matrix.one_mul (ad _ _ _), ← s1, Matrix.mul_assoc, ← s2, hY]
    simp only [← mulVec_mulVec, sub_mulVec, one_mulVec]
    rw [this, sub_self, mulVec_zero, mulVec_zero]⟩
  obtain ⟨h, -, hu, -, -, c₀, x, u, -⟩ := bs.2.1
  have q : w380013.Eq (⟨P.y, P.a, P.E * v083616 θ * S * P.E⟩ : w300491 e) (P.v475459 (w342685 p θ)) := ⟨_, cN.pow_left c, θ, hk, ty.symm, by
    change P.a * _ = _ * P.a
    rw [bs.1, mul_one, one_mul], by
    change P.E * _ = P.E * v083616 θ * S * P.E
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← w624511, ← Matrix.mul_assoc, ← Matrix.mul_assoc, s1, Matrix.one_mul]⟩
  obtain ⟨j', st⟩ := r2 _ gi (let ⟨_, _, _, w, k, o⟩ := w506488 u
    w374367 (w583579 (Q := ⟨P.y, P.a, P.E * v083616 θ * S * P.E⟩) (w623584 w) (w623584 w :) k (w669257.v419109 (w238020 o))) q)
  have z := E.w432474 st.2.2 (w400288 (w851189 u _) q) (w990750.w353656 u j') (.v419109 E.v (E.K ⊤) (v014755 u.1) _)
  rw [map_one, mul_one] at z
  have cm : w292559 e j * w292559 e j' = w292559 e j' * w292559 e j := by
    rw [← map_mul, ← map_mul, ((r1 _ _ ((r1 η j pp.1).1 _ _ st).1).1 _ _ ((r1 _ _ st).1 _ _ pp.1).1).2.1 (w863670 (w626589 p) adj (by
      have := ((h2 p e ‹_› (by omega)).2 _ (w121368 pp.1.1)).1.2 (w929975 p (w684624 t))
      rwa [fx, show ad D.L (w119390 p) (w929975 p (w684624 t)) = _ from (B.w600122 (w626589 p) _).symm] at this))]
  rw [key, key, (hu.map (w292559 e)).mul_right_cancel z, mulVec_mulVec, show _ * e.C j = _ from cm.symm, ← mulVec_mulVec]
  exact (mulVec_injective_iff_isUnit.2 ((E.v905798 e.W.subtype pp.1.2.1).1.1.1.map (w292559 e))).eq_iff.symm

open TensorProduct in
theorem fin {R : Type} [CommRing R] (S : Subring R) (h : S.subtype.Etale) (x₀ : R →+* ℂ) : {x : R →+* ℂ | ∀ s ∈ S, x s = x₀ s}.Finite := by
  letI := (x₀.comp S.subtype).toAlgebra
  have : Algebra.Etale S R := RingHom.etale_algebraMap.1 h
  have := Algebra.FormallyUnramified.finite_of_free ℂ (ℂ ⊗[S] R)
  exact Finite.of_injective (fun x => Algebra.TensorProduct.lift (AlgHom.id ℂ ℂ) (⟨x.1, fun s => x.2 s s.2⟩ : R →ₐ[S] ℂ) fun _ _ => .all _ _)
    fun x y e => Subtype.ext (RingHom.ext fun r => by
      have := DFunLike.congr_fun e (1 ⊗ₜ r)
      simp only [Algebra.TensorProduct.lift_tmul, map_one, one_mul] at this
      exact this)
open MvPolynomial NumberField in
theorem gen (fib : Top.w811979) {s K N} (g : w933418.w132440 C s K N) [FiniteDimensional ℚ K] {ζ : ℂ} (z : IsAlgebraic ℚ ζ) :
    ∃ (n c : ℕ) (r : Fin n → g.R), (∀ S : Subring g.R, (∀ i, r i ∈ S) → ∀ a, a ∈ S) ∧ ∀ x y E k η, g.w662836 x y E → C.w231743 k y →
      C.v489348 k y η → ∃ k' : H.w870640, k ≤ k' ∧ FiniteDimensional ℚ k' ∧ Module.finrank ℚ k' ≤ c * Module.finrank ℚ k ∧
        ∀ i : Option _, i.elim ζ (x ∘ r) ∈ k' ∧ w630828 (c * (η + 1)) (i.elim ζ (x ∘ r)) := by
  have : NumberField K := {}
  obtain ⟨n, φ, hφ⟩ := (Algebra.FiniteType.iff_quotient_mvPolynomial'' (R := ℤ) (S := g.R)).1 (RingHom.finiteType_algebraMap.1
    (RingHom.ext_int _ (algebraMap ℤ g.R) ▸ (RingHom.FiniteType.of_finitePresentation g.w368920.finitePresentation).comp
      ((RingHom.finiteType_algebraMap (A := 𝓞 K).2 inferInstance).comp (RingHom.finiteType_algebraMap (A := ℤ).2 inferInstance))))
  have w902116 : ∀ S : Subring g.R, (∀ i, φ (X i) ∈ S) → ∀ a, a ∈ S := fun S h a => by
    obtain ⟨a, rfl⟩ := hφ a
    induction a using MvPolynomial.induction_on with
    | C a => simp
    | add _ _ a b => exact map_add φ _ _ ▸ add_mem a b
    | mul_X _ i a => exact map_mul φ _ _ ▸ mul_mem a (h i)
  obtain ⟨r, w902116⟩ : ∃ r : Fin n → g.R, ∀ S : Subring g.R, (∀ i, r i ∈ S) → ∀ a, a ∈ S := ⟨_, w902116⟩
  let ι : 𝓞 K →+* ℂ := K.val.toRingHom.comp (algebraMap _ K)
  obtain ⟨c, h⟩ := fib _ _ {F | (∀ μ, IsAlgebraic ℚ (F.coeff μ)) ∧ ∀ x : g.R →+* ℂ, x.comp g.o = ι →
      eval (Sum.elim (x ∘ g.f) fun i : Option _ => i.elim ζ (x ∘ r)) F = 0} (fun _ h => h.1) fun p => by
    have w333840 : ∀ q, (∀ F : MvPolynomial _ ℂ, (∀ μ, IsAlgebraic ℚ (F.coeff μ)) ∧ (∀ x : g.R →+* ℂ, x.comp g.o = ι →
        eval (Sum.elim (x ∘ g.f) fun i : Option _ => i.elim ζ (x ∘ r)) F = 0) → eval (Sum.elim p q) F = 0) →
        ∃ x : g.R →+* ℂ, (x.comp g.o = ι ∧ x ∘ g.f = p) ∧ (fun i : Option _ => i.elim ζ (x ∘ r)) = q := fun q h => by
      have ev : ∀ p q P, eval (Sum.elim p q) (map ι (rename (Sum.map id some) P)) =
          eval₂Hom ι (Sum.elim p (q ∘ some) : Fin (C.r 3) ⊕ Fin n → ℂ) P := fun p q P => by
        rw [eval_map, eval₂_rename, Sum.elim_comp_map]; rfl
      obtain ⟨x, hx⟩ := w726954.v236714 (eval₂Hom g.o (Sum.elim g.f r)) (w902116 (RingHom.range _) fun i => ⟨X (.inr i), eval₂Hom_X' _ _ _⟩)
        (eval₂Hom ι (Sum.elim p (q ∘ some))) fun P e => ev p q P ▸ h _ ⟨fun μ => coeff_map ι _ μ ▸
          (Algebra.IsAlgebraic.isAlgebraic _).algHom K.val, fun x u => by
            have := congrArg x e
            rw [map_eval₂Hom, u, map_zero, show (fun i => x (Sum.elim g.f r i)) = _ from Sum.comp_elim x g.f r] at this
            exact (ev _ _ P).trans this⟩
      refine ⟨x, ⟨RingHom.ext fun a => by simpa using hx (.C a), funext fun i => by simpa using hx (X (.inl i))⟩, funext fun i => ?_⟩
      cases i with
      | some i => simpa using hx (X (.inr i))
      | none =>
        have := h (map (algebraicClosure ℚ ℂ).val.toRingHom (.C ⟨ζ, mem_algebraicClosure_iff.2 z⟩ - X (.inr none)))
          ⟨fun μ => by rw [coeff_map]; exact mem_algebraicClosure_iff.1 (Subtype.property _), fun x _ => by simp⟩
        simpa [sub_eq_zero] using this
    refine (Set.Finite.subset (Set.Finite.image _ (?_ : {x : g.R →+* ℂ | x.comp g.o = ι ∧ x ∘ g.f = p}.Finite)) w333840).countable
    obtain e | ⟨x₀, a, b⟩ := Set.eq_empty_or_nonempty {x : g.R →+* ℂ | x.comp g.o = ι ∧ x ∘ g.f = p}
    · exact Set.finite_empty.subset e.le
    obtain ⟨u, u1, w780697⟩ := g.eta
    refine (fin _ w780697 x₀).subset fun x m => ?_
    have l : Set.range g.o ∪ Set.range g.f ⊆ x.eqLocus x₀ := Set.union_subset (Set.range_subset_iff.2
      (DFunLike.congr_fun (m.1.trans a.symm))) (Set.range_subset_iff.2 (congrFun (m.2.trans b.symm)))
    exact Subring.closure_le (t := x.eqLocus x₀).2 (Set.insert_subset ((map_units_inv x u).trans
      ((congrArg _ (Subring.closure_le.2 l u1)).trans (map_units_inv x₀ u).symm)) l)
  refine ⟨n, c, r, w902116, fun x y E k η o i ⟨w512593, s, s0, hs⟩ => ?_⟩
  obtain ⟨m, -, f, -⟩ := g.fr x y E o
  obtain ⟨k', s', a1, a2, a3, w560602, w531508⟩ := h (x ∘ g.f) _ k (s * C.θ 3 y g.i) η (fun F h => h.2 x (RingHom.ext ((g.all x).1 ⟨y, E, o⟩))) i.2.1
    (mul_ne_zero s0 fun e => (C.base 3 three_pos dvd_rfl).1.model.ne y m (funext fun j => by rw [← f, e, mul_zero]; rfl)) w512593
    (Option.forall.2 ⟨by simpa using hs _, fun j => by
      rw [show s * C.θ 3 y g.i * (some j).elim 1 (x ∘ g.f) = s * C.θ 3 y j from (mul_assoc _ _ _).trans
        (congrArg _ ((mul_comm _ _).trans (f j)))]
      exact hs j⟩)
  have b := w531508 none
  rw [Option.elim_none, mul_one] at b
  exact ⟨k', a1, a2, a3, fun j => ⟨inv_mul_cancel_left₀ w560602 (j.elim ζ (x ∘ r)) ▸ mul_mem (inv_mem b.1) (w531508 (some j)).1, s', w560602, b.2,
    (w531508 (some j)).2⟩⟩

end w581521.w438664.w806956
