import P.M32477

set_option autoImplicit false
noncomputable section
open MvPolynomial w341306

namespace w675311.D.w311857
variable {s N n d a b : ℕ} {K Ω : Type} [Field K] [CharZero K] [Field Ω] [CharZero Ω]
theorem w187845 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (x : w141595 s N d → A) : map f (w770926 x) = w770926 fun α => f (x α) := by
  simp only [w770926, map_sum, map_monomial]
theorem v751435 {ι : Type} (f : K →+* Ω) (y : ι → K) (P : MvPolynomial ι ℚ) : aeval (fun i => f (y i)) P = f (aeval y P) := (comp_aeval_apply y f.toRatAlgHom P).symm
attribute [local irreducible] w141595 w547636 w770926

theorem v187697 (w582664 : w800738) (gg : w202802) (x : w141595 s N d → K) (top : IntermediateField.adjoin ℚ (Set.range x) = ⊤) (w951349 : ¬ w371974 n d a b (w770926 x)) :
    ∃ u : MvPolynomial (w141595 s N d) ℚ, aeval x u ≠ 0 ∧ ∀ y : w141595 s N d → Ω, w565168 x y → aeval y u ≠ 0 → ¬ w371974 n d a b (w770926 y) := by
  let f : MvPolynomial (w141595 s N d) ℚ →+* K := (aeval x : MvPolynomial (w141595 s N d) ℚ →ₐ[ℚ] K).toRingHom
  letI : Algebra (MvPolynomial (w141595 s N d) ℚ ⧸ RingHom.ker f) K := (RingHom.kerLift f).toAlgebra
  have am : ∀ P, algebraMap (MvPolynomial (w141595 s N d) ℚ ⧸ RingHom.ker f) K (Ideal.Quotient.mk _ P) = aeval x P := fun P => RingHom.kerLift_mk f P
  haveI := RingHom.ker_isPrime f
  haveI : CharZero (MvPolynomial (w141595 s N d) ℚ ⧸ RingHom.ker f) := RingHom.charZero (RingHom.kerLift f)
  haveI : FaithfulSMul (MvPolynomial (w141595 s N d) ℚ ⧸ RingHom.ker f) K :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.kerLift_injective f)
  haveI : IsFractionRing (MvPolynomial (w141595 s N d) ℚ ⧸ RingHom.ker f) K := IsFractionRing.of_field _ _ fun z => by
    obtain ⟨p, q, e⟩ := (IntermediateField.mem_adjoin_range_iff ℚ x z).1 (top.ge trivial)
    exact ⟨Ideal.Quotient.mk _ p, Ideal.Quotient.mk _ q, by rw [am, am, e]⟩
  obtain ⟨u, u0, hu⟩ := gg s N n d a b (MvPolynomial (w141595 s N d) ℚ ⧸ RingHom.ker f) K (w770926 fun α => Ideal.Quotient.mk _ (X α))
    ((w582664 s N _ 0).2.2.2.2.1 d _).1
  obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective u
  refine ⟨u, fun z => u0 (Ideal.Quotient.eq_zero_iff_mem.2 z), fun y h ne p => w951349 ?_⟩
  have r := hu Ω (Ideal.Quotient.lift _ (aeval y : MvPolynomial (w141595 s N d) ℚ →ₐ[ℚ] Ω).toRingHom fun P m => h P m) ne (by
    rw [w187845]
    exact (congrArg (fun t => w371974 n d a b (w770926 t)) (funext fun α => aeval_X (R := ℚ) y α)).mpr p)
  rw [w187845] at r
  exact (congrArg (fun t => w371974 n d a b (w770926 t)) (funext fun α => (am _).trans (aeval_X x α))).mp r

theorem v537254 [IsAlgClosed Ω] (o : w591775) (loc : w360574) (w059429 : w410865) (act : w713815) (fib : w743779) (a0 : 0 < a) (w097175 : w011840 a b) (f : K →+* Ω) (T : Finset K)
    (fg : (⊤ : IntermediateField ℚ K).FG) : ∃ c : Finset (w572068 s N Ω), ∀ F : w572068 s N K, w932775 n d a b T F → ∃ h : GL (Fin N) Ω, w547636 h.val (map f F) ∈ c := by
  classical
  obtain ⟨t, ψ, A, ia, hA⟩ := act s N (N - (n + 1)) d
  obtain ⟨q, q0, full⟩ := o.w798208 s N d
  obtain ⟨c, hc⟩ := w059429 _ _ K t A ψ _ (insert (q : K)⁻¹ T) ia fg (w572068 s N Ω) (fun y => w371974 n d a b (w770926 y))
    (fun y z => ∃ h : GL (Fin N) Ω, w547636 h.val (w770926 fun α => f (y α)) = z) fun E _ _ x top => (em (w371974 n d a b (w770926 x))).symm.imp (v187697 o.w547636 o.w532098 x top) fun w281695 => by
      obtain ⟨p, τ, g, w353116, low⟩ := w097175 s N n d t E x ψ top w281695 fun O => ((hA E x).1 O).1
      refine ⟨p, τ, loc E _ t p x ψ τ top w353116, fun u₀ w hw => (fib s N d p E x τ g u₀ w top hw low).imp fun u hu => ⟨hu.1, fun v => ?_⟩⟩
      refine (hu.2 Ω fun i => f (v i)).imp fun c hc y sp ne _ w573381 => ?_
      obtain ⟨h, m⟩ := hc (fun α => f (y α)) (fun P z => by rw [v751435, sp P z, map_zero]) (by rw [v751435]; exact (map_ne_zero f).2 ne) fun i => by rw [v751435, v751435, w573381, map_div₀]
      exact ⟨_, m, h, rfl⟩
  refine ⟨c, fun F ⟨w281695, w338389⟩ => ?_⟩
  have ge : ∀ (u : Kˣ) (g : GL (Fin N) K), w371974 n d a b (C (u : K) * w547636 g.val F) := fun u g =>
    (((o.w149801 s N n d a b K _).1 (((o.w149801 s N n d a b K F).1 w281695).1 g).1).2.1 u).1
  have mv : ∀ (u v : K) g h, C v * w547636 h (C u * w547636 g F) = C (v * u) * w547636 (g * h) F := fun u v g h => by
    rw [(o.w547636 s N K _).2.2.1, (o.w547636 s N K F).2.1, map_mul, mul_assoc]
  obtain ⟨y, ⟨u, g, e⟩, z, m, h, rfl⟩ := hc {y | ∃ (u : Kˣ) (g : GL (Fin N) K), w770926 y = C (u : K) * w547636 g.val F} ⟨fun y ⟨u, g, e⟩ => ⟨fun γ ⟨⟨G, g1, _⟩, V, v1, _⟩ => by
      have v0 : γ (.inr (0, 0)) ≠ 0 := left_ne_zero_of_mul_eq_one (((Matrix.mul_apply.trans (Fin.sum_univ_one _)).symm.trans (congrFun (congrFun v1 0) 0)).trans (Matrix.one_apply_eq 0))
      obtain ⟨w, hw⟩ := (IsUnit.of_mul_eq_one _ g1).map (Rat.castHom K).mapMatrix
      refine ⟨Units.mk0 _ (Rat.cast_ne_zero.2 v0) * u, g * w, ((hA K y).2 _).trans ?_⟩
      rw [e, mv, Units.val_mul g, hw]
      rfl, fun y' ⟨u', g', e'⟩ => ⟨Sum.elim (fun i => (g⁻¹ * g').val i.1 i.2) fun _ => (u' * u⁻¹ : Kˣ), funext fun α => by
      have w : w770926 (w754151 A (Sum.elim (fun i => (g⁻¹ * g').val i.1 i.2) fun _ => ((u' * u⁻¹ : Kˣ) : K)) y) = C ((u' * u⁻¹ : Kˣ) : K) * w547636 (g⁻¹ * g').val (w770926 y) := (hA K y).2 _
      rw [e, mv, ← Units.val_mul, ← Units.val_mul, inv_mul_cancel_right, mul_inv_cancel_left, ← e'] at w
      exact (((o.w547636 s N K F).2.2.2.2.1 d _).2 α).symm.trans ((congrArg (fun G : w572068 s N K => G.coeff α.1) w.symm).trans (((o.w547636 s N K F).2.2.2.2.1 d _).2 α))⟩⟩, fun O hO => by
      obtain ⟨u, g, w⟩ := w338389 O fun t m => hO t (Finset.mem_insert_of_mem m)
      have e := ((o.w547636 s N K _).2.2.2.1 d (ge u g).w248965).2.2.2
      have v := (O.valuation_le_one_iff _).2 (hO _ (Finset.mem_insert_self _ _))
      rw [map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 (Nat.cast_ne_zero.2 q0.ne'))] at v
      refine ⟨_, ⟨u, g, e⟩, ((hA K _).1 O).2 ?_⟩
      rw [e]
      exact full n a b K O _ a0 (le_antisymm ((O.valuation_le_one_iff _).2 (natCast_mem O q)) v) (ge u g) w⟩ fun y ⟨u, g, e⟩ => (congrArg (w371974 n d a b) e).mpr (ge u g)
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (f u) (mul_pos s.succ_pos w281695.pos)
  have w575353 : r ≠ 0 := fun z => (map_ne_zero f).2 u.ne_zero (by rw [← hr, z, zero_pow (mul_pos s.succ_pos w281695.pos).ne'])
  obtain ⟨w, hw⟩ : IsUnit (r • g.val.map f) := by
    rw [Algebra.smul_def]
    exact (w575353.isUnit.map _).mul (g.isUnit.map f.mapMatrix)
  have k := (o.w547636 s N K F).2.2.2.2.2.1 Ω f
  refine ⟨w * h, ?_⟩
  rwa [Units.val_mul, ← (o.w547636 s N Ω _).2.1, hw, ((o.w547636 s N Ω _).2.2.2.1 d (k.2.2.2.2 d w281695.w248965)).2.1, hr, ← k.1, ← map_C f, ← map_mul, ← e, w187845]
end w675311.D.w311857

theorem w675311.D.w966794 : w675311.D.w591775 → w675311.D.w360574 → w675311.D.w410865 → w675311.D.w713815 → w675311.D.w743779 → w675311.D.w233268 :=
  fun o loc w059429 act fib _ _ a0 w097175 _ _ _ _ K _ _ T fg => w675311.D.w311857.v537254 o loc w059429 act fib a0 w097175 (algebraMap K (AlgebraicClosure K)) T fg
