import P.M34195
import P.M35742
import P.M91952

set_option autoImplicit false
noncomputable section
namespace w581521.w167885
open Matrix MvPolynomial NumberField w581521.w933418 Subring

theorem w008347 (τ : w340002 →+* ℂ) : ∃ σ : ℂ ≃+* ℂ, ∀ c : w340002, σ c = τ c :=
  (w810138.F.w094303 w340002.toSubfield ((Algebraic.countable ℚ ℂ).mono fun _ h => mem_algebraicClosure_iff.1 h)).1 τ
theorem w967573 {S R k : Type} [CommRing S] [CommRing R] [Field k] [IsAlgClosed k] {φ : S →+* R} (i : φ.IsIntegral)
    (j : Function.Injective φ) (ε : S →+* k) : ∃ ε' : R →+* k, ε'.comp φ = ε := by
  algebraize [φ]
  haveI := RingHom.ker_isPrime ε
  obtain ⟨q, -, _, e⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := R) (RingHom.ker ε) ⊥
    ((RingHom.injective_iff_ker_eq_bot φ).1 j ▸ bot_le :)
  haveI : q.LiesOver (RingHom.ker ε) := ⟨e.symm⟩
  letI := ε.kerLift.toAlgebra
  haveI : FaithfulSMul (S ⧸ RingHom.ker ε) k := (faithfulSMul_iff_algebraMap_injective _ _).2 ε.kerLift_injective
  haveI : Module.IsTorsionFree (S ⧸ RingHom.ker ε) (R ⧸ q) :=
    Module.isTorsionFree_iff_algebraMap_injective.2 (FaithfulSMul.algebraMap_injective _ _)
  let ψ : (R ⧸ q) →ₐ[S ⧸ RingHom.ker ε] k := IsAlgClosed.lift
  exact ⟨ψ.toRingHom.comp (Ideal.Quotient.mk q), RingHom.ext fun a => ψ.commutes (Ideal.Quotient.mk _ a)⟩
section
variable {F : Type} [Field F] [CharZero F] {S : Subring F} {a : F}
def v385319 (S : Subring F) : Subring F where
  carrier := {a | ∃ n : ℕ, n ≠ 0 ∧ n * a ∈ S}
  mul_mem' := fun ⟨n, n0, u⟩ ⟨k, w450000, w⟩ => ⟨n * k, mul_ne_zero n0 w450000, by convert mul_mem u w using 1; push_cast; ring⟩
  one_mem' := ⟨1, by simp⟩
  add_mem' := fun ⟨n, n0, u⟩ ⟨k, w450000, w⟩ => ⟨n * k, mul_ne_zero n0 w450000, by
    convert add_mem (mul_mem (natCast_mem S k) u) (mul_mem (natCast_mem S n) w) using 1; push_cast; ring⟩
  zero_mem' := ⟨1, by simp⟩
  neg_mem' := fun ⟨n, n0, u⟩ => ⟨n, n0, by simpa using u⟩
theorem w548620 : S ≤ v385319 S := fun a u => ⟨1, one_ne_zero, by simpa using u⟩
theorem w975736 : letI := (inclusion (w548620 (S := S))).toAlgebra; IsLocalization ((nonZeroDivisors ℕ).map (Nat.castRingHom S)) (v385319 S) := by
  letI := (inclusion (w548620 (S := S))).toAlgebra
  refine ⟨?_, fun ⟨a, n, n0, u⟩ => ⟨⟨⟨_, u⟩, _, n, mem_nonZeroDivisors_of_ne_zero n0, rfl⟩, Subtype.ext (mul_comm _ _)⟩,
    fun e => ⟨1, congrArg _ (inclusion_injective _ e)⟩⟩
  rintro ⟨_, n, m, rfl⟩
  have : (n : F) ≠ 0 := Nat.cast_ne_zero.2 (nonZeroDivisors.ne_zero m)
  exact .of_mul_eq_one ⟨(n : F)⁻¹, n, nonZeroDivisors.ne_zero m, by simp [this]⟩ (Subtype.ext (mul_inv_cancel₀ this))
theorem w420121 (i : IsIntegral (v385319 S) a) : ∃ n : ℕ, n ≠ 0 ∧ IsIntegral S (n * a) := by
  letI := (inclusion (w548620 (S := S))).toAlgebra
  haveI := w975736 (S := S)
  haveI : IsScalarTower S (v385319 S) F := .of_algebraMap_eq fun _ => rfl
  obtain ⟨⟨_, n, m, rfl⟩, u⟩ := i.exists_multiple_integral_of_isLocalization ((nonZeroDivisors ℕ).map (Nat.castRingHom S)) a
  exact ⟨n, nonZeroDivisors.ne_zero m, u⟩
theorem w705714 {k : Type} [Field k] [CharZero k] (ε : S →+* k) : ∃ ε' : v385319 S →+* k, ε'.comp (inclusion w548620) = ε := by
  letI := (inclusion (w548620 (S := S))).toAlgebra
  haveI := w975736 (S := S)
  exact ⟨_, IsLocalization.lift_comp (M := (nonZeroDivisors ℕ).map (Nat.castRingHom S)) (by
    rintro ⟨_, n, m, rfl⟩; simpa using nonZeroDivisors.ne_zero m)⟩
end
theorem w135425 {a : ℂ} (n : a ≠ 0) : (⊤ : ValuationSubring ℂ).valuation a = 1 :=
  ((⊤ : ValuationSubring ℂ).valuation_eq_one_iff ⟨a, trivial⟩).1 (.of_mul_eq_one ⟨a⁻¹, trivial⟩ (Subtype.ext (mul_inv_cancel₀ n)))
section
variable {D : w063846} {C : D.v410370} {σ τ : ℂ ≃+* ℂ} {y y' y'' : w295602 D.n ℝ} {u u' : ℕ → w427199 D.n ℤ} {M : ℕ} {K : w559729}
theorem w104479 (h : C.w180751 σ y y' u) : ∃ w, C.w180751 σ.symm y' y w ∧ ∀ N, 0 < N → w217210 N (w N * u N) 1 ∧ w217210 N (u N * w N) 1 := by
  obtain ⟨w, a, b⟩ := C.inv _ _ _ _ h
  obtain ⟨w', -, c⟩ := C.inv _ _ _ _ a
  refine ⟨w, a, fun N n => ⟨b N n, w917721 (w204442 (w917721 (B := w' N * w N * u N) ?_ ?_) w608540) (c N n)⟩⟩
  · simpa using w204442 (w125699 (c N n)) (w608540 (A := u N))
  · simpa [mul_assoc] using w204442 (w608540 (A := w' N)) (b N n)
theorem w144619 (h : C.w180751 σ y y' u) (h' : C.w180751 σ y y'' u') (m : 0 < M) (e : w217210 M (u M) (u' M)) : ∃ γ ∈ D.w499190 M, y'' = v089970 γ y' := by
  obtain ⟨γ, k, a, b⟩ := w355095 h h'
  obtain ⟨w, -, c⟩ := w104479 h
  refine ⟨γ, w257436.2 ⟨(w257436.1 k).1, w917721 ?_ (w917721 (w204442 (w125699 (w917721 e (b M m))) w608540) (c M m).2)⟩, a⟩
  simpa [mul_assoc] using w204442 (w608540 (A := γ.1)) (w125699 (c M m).2)
theorem w704268.at (h : w704268 C σ M) (l : w143928 M) (m : y ∈ D.X) : ∃ y' u, C.w180751 σ y y' u ∧ w217210 M (u M) 1 :=
  let ⟨_, _, _, a, b⟩ := h; let ⟨y', w, c, d⟩ := w178232 a l.1 l.2 m; ⟨y', w, c, w917721 d b⟩
theorem w954009 (m : y ∈ D.X) : C.w180751 (.refl ℂ) y y fun _ => 1 := by simpa [v834731] using w291326 (C := C) (one_mem _) m
theorem w704268.v419109 : w704268 C (.refl ℂ) M := ⟨_, _, _, w954009 (mem_connectedComponentIn D.mem), w608540⟩
theorem w704268.symm (h : w704268 C σ M) (l : w143928 M) : w704268 C σ.symm M :=
  let ⟨_, _, _, a, b⟩ := h; let ⟨w, c, d⟩ := w104479 a
  ⟨_, _, w, c, w917721 (by simpa using w204442 (w608540 (A := w M)) (w125699 b)) (d M l.1).1⟩
theorem w704268.trans (h : w704268 C σ M) (h' : w704268 C τ M) (l : w143928 M) : w704268 C (σ.trans τ) M :=
  let ⟨_, _, _, a, b⟩ := h; let ⟨_, _, c, d⟩ := h'.at l (C.wf _ _ _ _ a).2.1
  ⟨_, _, _, C.mul _ _ _ _ _ _ _ a c, by simpa using w204442 d b⟩
theorem w704268.v375454 (h : w704268 C σ M) (m : 0 < M) {M' : ℕ} (l : M' ∣ M) : w704268 C σ M' :=
  let ⟨_, _, _, a, b⟩ := h; ⟨_, _, _, a, w917721 (w668018 a m l) (w825642 l b)⟩
theorem v050344.symm (h : v050344 K σ) : v050344 K σ.symm := fun a m => σ.symm_apply_eq.2 (h a m).symm
theorem v050344.trans (h : v050344 K σ) (h' : v050344 K τ) : v050344 K (σ.trans τ) := fun a m => (congrArg τ (h a m)).trans (h' a m)
theorem w338237 [FiniteDimensional ℚ K] (h : ∀ a : 𝓞 K, σ (a : K) = (a : K)) : v050344 K σ := fun a m => by
  haveI : NumberField K := ⟨⟩
  obtain ⟨b, c, -, e⟩ := IsFractionRing.div_surjective (A := 𝓞 K) (⟨a, m⟩ : K)
  rw [show a = (b : K) / (c : K) from (congrArg Subtype.val e).symm, map_div₀, h, h]
variable {V : ValuationSubring ℂ}
theorem v821721.symm (h : v821721 V σ) : v821721 V σ.symm := fun x a => by
  simpa using (h _ (a.algHom σ.symm.toRingHom.toRatAlgHom)).symm
theorem v821721.trans (h : v821721 V σ) (h' : v821721 V τ) : v821721 V (σ.trans τ) := fun x a => (h' _ (a.algHom σ.toRingHom.toRatAlgHom)).trans (h x a)
end

namespace w128585
variable {D : w063846} {C : D.v410370} {s : v088177} {K : w559729} {W : w128585 D C s K} {y y' : w295602 D.n ℝ} {a a' a'' : W.F} {z z' : ℂ} {S S' : Subring W.F}
  {O : Subring ℂ} {M M' : ℕ} {i : Fin (C.r 3)} {j : Fin W.n} {σ τ : ℂ ≃+* ℂ} {u : ℕ → w427199 D.n ℤ} {u₀ : w427199 D.n ℤ} {Ψ : W.F ≃+* W.F}
  {V : ValuationSubring ℂ}
theorem w377245 : W.w473227 (S ⊔ w220534 W.F ⊤) ≤ v385319 (W.w473227 S) := fun a h => by
  have : S ⊔ w220534 W.F ⊤ ≤ W.w473227 (v385319 S) := sup_le (w548620.trans w708049) (w647731 fun c _ =>
    (Algebra.IsIntegral.isIntegral (R := ℚ) c).map_of_comp_eq ((Rat.castHom W.F).codRestrict (v385319 S) fun q =>
      ⟨q.den, q.den_ne_zero, (congrArg (· ∈ S) (by rw [← map_natCast (Rat.castHom W.F), ← map_mul, q.den_mul_eq_num, map_intCast])).mpr
        (intCast_mem S q.num)⟩) _ (Subsingleton.elim _ _))
  exact w420121 (w277693 this h)
theorem w953383 (ε : S →+* ℂ) : ∃ ε' : W.w473227 (S ⊔ w220534 W.F ⊤) →+* ℂ, ε'.comp (inclusion (le_sup_left.trans w708049)) = ε := by
  obtain ⟨ε₁, rfl⟩ := w967573 (φ := inclusion (w708049 (S := S))) (fun a => integralClosure.isIntegral a) (inclusion_injective _) ε
  obtain ⟨ε₂, rfl⟩ := w705714 ε₁
  exact ⟨ε₂.comp (inclusion w377245), rfl⟩
theorem w813054 : W.B ⊤ M i ≤ v385319 (W.B O M i) := fun _ h =>
  let ⟨n, a, b⟩ := w377245 (S := W.Z O i) (w768119 (w319990 le_sup_right fun l => le_sup_left (a := W.Z O i) (w706542 l)) h.2)
  ⟨n, a, mul_mem (natCast_mem _ n) h.1, b⟩
theorem w961491 (l : S ≤ S' ⊔ w220534 W.F O) : v385319 S ≤ S' ⊔ w220534 W.F ⊤ := fun a ⟨n, n0, h⟩ => by
  simpa [n0] using mul_mem (le_sup_right (a := S') (w320738 (O := ⊤) (c := (n : w340002)⁻¹) trivial)) (sup_le_sup_left (w658033 le_top) _ (l h))
theorem w696799.c (h : W.w696799 σ u Ψ) (c : w340002) : Ψ (algebraMap _ _ c) = algebraMap _ _ (v728589 σ c) := h.cs c _ rfl
theorem w696799.c' (h : W.w696799 σ u Ψ) (c : w340002) : Ψ.symm (algebraMap _ _ c) = algebraMap _ _ (v728589 σ.symm c) :=
  Ψ.symm_apply_eq.2 (h.cs _ c (σ.apply_symm_apply _).symm).symm
theorem w696799.w473227 (h : W.w696799 σ u Ψ) (d : v821721 V σ) : Ψ a ∈ W.w473227 (W.Z V.toSubring i) ↔ a ∈ W.w473227 (W.Z V.toSubring i) := by
  have k : ∀ (σ : ℂ ≃+* ℂ) (Ψ : W.F ≃+* W.F), v821721 V σ → (∀ c, Ψ (algebraMap _ _ c) = algebraMap _ _ (v728589 σ c)) →
      (∀ l, Ψ (W.f i l) = W.f i l) → ∀ a ∈ W.w473227 (W.Z V.toSubring i), Ψ a ∈ W.w473227 (W.Z V.toSubring i) := fun σ Ψ d c f a =>
    w549229 Ψ.toRingHom fun s m => w708049 (w319990 (S := (W.Z V.toSubring i).comap Ψ.toRingHom) (w647731 fun x u =>
      (congrArg (· ∈ W.Z V.toSubring i) (c x)).mpr (le_sup_left (a := w220534 _ _) (w320738 ((d _ (mem_algebraicClosure_iff.1 x.2)).2 u))))
      (fun l => (congrArg (· ∈ W.Z V.toSubring i) (f l)).mpr (w706542 l)) m)
  exact ⟨fun m => Ψ.symm_apply_apply a ▸ k _ _ d.symm h.c' (fun l => Ψ.symm_apply_eq.2 (h.fx i l).symm) _ m, k _ _ d h.c (h.fx i) a⟩
theorem w696799.B (h : W.w696799 σ u Ψ) (d : v821721 V σ) (l : w143928 M) : Ψ a ∈ W.B V.toSubring M i ↔ a ∈ W.B V.toSubring M i :=
  and_congr (h.lv M l a).1 (h.w473227 d)
theorem w773707.v694194 {u₁ : w427199 D.n ℤ} (h : W.w773707 σ M u₀ a a') (e : w217210 M u₁ u₀) : W.w773707 σ M u₁ a a' := fun y y' w z m c => h y y' w z m (w917721 c e)
theorem w773707.v375454 (h : W.w773707 σ M u₀ a a') (m : 0 < M') (l : M ∣ M') : W.w773707 σ M' u₀ a a' := fun y y' w z k c =>
  h y y' w z k (w917721 (w668018 k m l) (w825642 l c))
theorem w022746.v062926 {N p : ℕ} {v : v921748 p} (P : W.w022746 N v) [FiniteDimensional ℚ K] (d : v821721 v.V σ) : v050344 K σ := by
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 P.pr.1.ne_zero
  have k : ∀ n : ℕ, ∀ a ∈ K, a ∈ v.V → ∃ w : v.V, σ a - a = p ^ n * w := fun n => by
    induction n with
    | zero => exact fun a m u => ⟨⟨_, sub_mem ((d a ((Algebra.IsAlgebraic.isAlgebraic (⟨a, m⟩ : K)).algHom K.val)).2 u) u⟩, by simp⟩
    | succ n ih =>
      intro a m u
      obtain ⟨z, e⟩ := P.pr.2.2.2 a m u
      refine (ih _ (div_mem (sub_mem m (intCast_mem K z)) (natCast_mem K p)) e).imp fun w hw => ?_
      rw [pow_succ', mul_assoc, ← hw, map_div₀, map_sub, map_intCast, map_natCast]; field_simp; ring
  have e : ∀ a ∈ K, a ∈ v.V → σ a = a := fun a m u => by
    obtain ⟨w, hw⟩ := k 0 a m u
    have := P.pr.2.2.1.toIsHausdorff.haus w fun n => by
      obtain ⟨x, hx⟩ := k n a m u
      rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      exact ⟨x, Subtype.ext (by simpa using hw.symm.trans hx)⟩
    simpa [this, sub_eq_zero] using hw
  exact fun a m => (v.V.mem_or_inv_mem a).elim (e a m) fun u => inv_injective ((map_inv₀ σ a).symm.trans (e _ (inv_mem m) u))
theorem w022746.v885041 {N p : ℕ} {v : v921748 p} (P : W.w022746 N v) : v.V.valuation N = 1 := by
  obtain ⟨a, b, e⟩ := ((P.pr.1.coprime_iff_not_dvd.2 fun d => P.pr.2.1 (d.mul_left 3)).cast : IsCoprime (p : v.V) N)
  refine (v.V.valuation_eq_one_iff N).1 (isUnit_of_mul_isUnit_right ((IsLocalRing.isUnit_or_isUnit_of_add_one e).resolve_left fun u => ?_))
  exact v.lt.ne ((v.V.valuation_eq_one_iff p).1 (isUnit_of_mul_isUnit_right u))

variable {l N : ℕ} {H : w692049.w555103 s.N l} (A : W.w706838 H N)
include A
namespace w706838
theorem w034092 (h : W.w696799 σ u Ψ) (k : v050344 K σ) (m : a ∈ W.S j) : Ψ a = a := by
  have c : ∀ b, Ψ (W.κ b) = W.κ b := fun b => let ⟨c, e, _, w⟩ := A.w927159 b; w ▸ h.cs c c (e ▸ k _ (b : K).2).symm
  refine (A.w842204 (S := Ψ.toRingHom.eqLocus (.id _))).2 ⟨⟨c, h.fx _⟩, by simp, (map_inv₀ Ψ _).trans (congrArg _ ?_)⟩ m
  exact v132512 (S := Ψ.toRingHom.eqLocus (.id _)) c (h.fx _) _
theorem w575726 (k : v050344 K σ) : w704268 C σ 3 :=
  ⟨_, (C.ex 3 σ three_pos dvd_rfl (k _ A.fin.2.1)).1 _ (mem_connectedComponentIn D.mem)⟩
theorem w696581 (l : W.S j ≤ S) (h : W.v869863 S σ) : v050344 K σ :=
  haveI := A.fin.1; w338237 fun a => let ⟨c, e, _, w⟩ := A.w927159 a; e ▸ h c (w ▸ l (A.w011437 a))
theorem w633468 (c : w340002) : W.w773707 σ M u₀ (algebraMap _ _ c) (algebraMap _ _ (v728589 σ c)) := fun _ _ _ _ m _ e =>
  (A.w688498 e.1 c).v584265 e ▸ A.w688498 (C.wf _ _ _ _ m).2.1 _
theorem w237743 (l : 0 < M) (m : a' ∈ W.v080436 M)
    (h : ∀ y z, W.w820043 y a z → ∃ y' u, C.w180751 σ y y' u ∧ w217210 M (u M) u₀ ∧ W.w820043 y' a' (σ z)) : W.w773707 σ M u₀ a a' := fun y _ _ z k c e => by
  obtain ⟨_, _, k', c', e'⟩ := h y z e
  obtain ⟨γ, g, rfl⟩ := w144619 k' k l (w917721 c' (w125699 c))
  exact A.w444696 g m e'
theorem w081426 (l : 0 < M) (m : a ∈ W.v080436 M) : W.w773707 (.refl ℂ) M 1 a a := A.w237743 l m fun _ _ e => ⟨_, _, w954009 e.1, w608540, e⟩
theorem w637359 (k : v050344 K σ) (m : C.w180751 σ y y' u) (l : 0 < M) (h : W.w773707 σ M (u M) a a') (h' : W.w773707 σ M (u M) a a'') : a' = a'' := by
  classical
  obtain ⟨Ψ, c⟩ := A.act σ _ _ _ k m
  obtain ⟨L, q, e⟩ := A.w441847 (Ψ.symm (a' - a''))
  obtain ⟨x, r, t⟩ := A.den {a, Ψ.symm (a' - a'')}
  obtain ⟨z, e1, -⟩ := t a (by simp)
  obtain ⟨z', e2, w694113⟩ := t (Ψ.symm (a' - a'')) (by simp)
  obtain ⟨x', w, n, g⟩ := w178232 m (mul_pos l q.1) (q.2.mul_left M) r
  have cg : ∀ Q, Q ∣ M * L → w217210 Q (w Q) (u Q) := fun Q d =>
    w917721 (w668018 n (mul_pos l q.1) d) (w917721 (w825642 d g) (w125699 (w668018 m (mul_pos l q.1) d)))
  have := (c.lv L q _).2 e x x' w z' n (cg _ (dvd_mul_left _ _)) e2
  rw [Ψ.apply_symm_apply] at this
  have := this.v584265 ((h x x' w z n (cg _ (dvd_mul_right _ _)) e1).v121055 (h' x x' w z n (cg _ (dvd_mul_right _ _)) e1))
  exact sub_eq_zero.1 ((map_eq_zero Ψ.symm).1 (w694113 (by simpa using this)))
theorem w134035 (k : v050344 K σ) (l : w143928 M) (m : w704268 C σ M) : ∃ u Ψ, W.w696799 σ u Ψ ∧ ∀ a ∈ W.v080436 M, ∀ a', W.w773707 σ M 1 a a' ↔ Ψ a = a' := by
  obtain ⟨_, _, u, m, g⟩ := m
  obtain ⟨Ψ, c⟩ := A.act σ _ _ _ k m
  exact ⟨u, Ψ, c, fun a e a' => ⟨fun h => A.w637359 k m l.1 ((c.lv M l a).2 e) (h.v694194 g), fun h => h ▸ ((c.lv M l a).2 e).v694194 (w125699 g)⟩⟩
theorem w752694 (k : v050344 K σ) (l : w143928 M) : ∃ T : Subring W.F, ∀ a ∈ W.v080436 M, a ∈ T ↔ W.w773707 σ M 1 a a := by
  by_cases m : w704268 C σ M
  · obtain ⟨_, Ψ, -, h⟩ := A.w134035 k l m
    exact ⟨Ψ.toRingHom.eqLocus (.id _), fun a e => (h a e a).symm⟩
  · exact ⟨⊤, fun a _ => ⟨fun _ y y' u _ q c => (m ⟨y, y', u, q, c⟩).elim, fun _ => trivial⟩⟩
theorem w755668 (k : v050344 K σ) (l : w143928 M) (m : a ∈ W.S j) : W.w773707 σ M u₀ a a := fun y y' u z q _ e => by
  obtain ⟨Ψ, c⟩ := A.act σ _ _ _ k q
  exact A.w034092 c k m ▸ (c.lv M l a).2 (A.w936024 l.2 m) y y' u z q w608540 e
theorem w086033 (l : w143928 M) (m : w704268 C σ M) (m' : w704268 C τ M) (e : a'' ∈ W.v080436 M) (h : W.w773707 σ M 1 a a') (h' : W.w773707 τ M 1 a' a'') :
    W.w773707 (σ.trans τ) M 1 a a'' := A.w237743 l.1 e fun y z q =>
  let ⟨_, _, b, c⟩ := m.at l q.1; let ⟨_, _, b', c'⟩ := m'.at l (C.wf _ _ _ _ b).2.1
  ⟨_, _, C.mul _ _ _ _ _ _ _ b b', by simpa using w204442 c' c, h' _ _ _ _ b' c' (h _ _ _ _ b c q)⟩
theorem w066414 (k : v050344 K σ) (l : w143928 M) (m : w704268 C σ M) (e : a' ∈ W.v080436 M) (h : W.w773707 σ M 1 a a') : W.w773707 σ.symm M 1 a' a := by
  obtain ⟨_, Ψ, c, w⟩ := A.w134035 k.symm l (m.symm l)
  have := A.w086033 l m (m.symm l) ((c.lv M l _).1.2 e) h ((w _ e _).2 rfl)
  rw [RingEquiv.self_trans_symm] at this
  exact (w _ e _).2 (A.ext fun y z q => this _ _ _ _ (w954009 q.1) w608540 q).symm
theorem w065914 (n : V.valuation N = 1) (l : w143928 M) (h : W.S j ≤ S) (h' : S ≤ W.S j ⊔ W.B V.toSubring M (W.i j)) :
    W.v522024 V.toSubring M (W.i j) S := by
  refine ⟨l, h'.trans (sup_le (A.w936024 l.2) inf_le_left), _, A.w936024 l.2 (A.w612190 j), (A.gen j).2.1,
    w708049 (le_sup_left (a := S) (h (A.w842204.1 le_rfl).2.2)), fun a m => ?_⟩
  obtain ⟨n, u⟩ := (sup_le ((le_sup_left.trans (A.w092841 V n).le).trans fun _ ⟨n, u⟩ => ⟨n, w708049 u⟩) (inf_le_right.trans (w151181 _)) :
    W.S j ⊔ W.B V.toSubring M (W.i j) ≤ w661122 _ _ (w708049 (A.w780204 V))) (h' m)
  exact ⟨n, by rw [pow_succ', mul_assoc]; exact mul_mem (w708049 (A.w780204 V)) u⟩
theorem w665601 (j : Fin W.n) : ∃ T ∈ C.𝒯 3, ∀ l ∈ T, IsUnit (⟨_, A.w618466 l⟩ : W.S j) := by
  obtain ⟨T, m, q⟩ := A.w984460 j
  refine ⟨T, m, fun l k => ?_⟩
  obtain ⟨P, q⟩ := q l (.inr k)
  refine .of_mul_eq_one (⟨_, v132512 A.w011437 A.w618466 P⟩ * ⟨_, (A.w842204.1 le_rfl).2.2⟩) (Subtype.ext ?_)
  exact (mul_assoc _ _ _).symm.trans ((congrArg (· * _) (by simp [w128585.h, q, f]; exact .inl rfl)).trans (mul_inv_cancel₀ (A.gen j).2.1))
theorem w023841 (ε : S →+* ℂ) (l : W.S j ≤ S) (o : W.v522024 O M (W.i j) S) : ∃ (σ : ℂ ≃+* ℂ) (y : _), W.w300491 y (σ.symm.toRingHom.comp ε) := by
  obtain ⟨lv, sl, h, hl, h0, hi, k⟩ := o
  obtain ⟨ε, rfl⟩ := w953383 ε
  have b : W.B ⊤ M (W.i j) ≤ W.w473227 (S ⊔ w220534 W.F ⊤) := inf_le_right.trans (w768119 (A.w112907.trans (sup_le_sup_right l _)))
  obtain ⟨σ, e⟩ := w008347 (ε.comp ((algebraMap w340002 W.F).codRestrict _ fun c => w708049 (le_sup_right (a := S) (w320738 trivial))))
  obtain ⟨T, m, q⟩ := A.w665601 j
  obtain ⟨y, u⟩ := A.w715738 M _ (σ.symm.toRingHom.comp (ε.comp (inclusion b))) lv (fun a c w => σ.symm_apply_eq.2
    ((congrArg ε (Subtype.ext w)).trans (e c).symm)) (A.w096560 j) ⟨T, m, fun r t a w => (congrArg (fun x => σ.symm (ε x)) (Subtype.ext w)).trans_ne
      ((q r t).map (σ.symm.toRingHom.comp (ε.comp (inclusion (l.trans (le_sup_left.trans w708049)))))).ne_zero⟩
  have hb : h ∈ W.B ⊤ M (W.i j) := let ⟨n, w⟩ := k 1 (one_mem _)
    ⟨hl, w768119 (w321681 le_top) (IsIntegral.of_pow n.succ_pos (mul_one (h ^ (n + 1)) ▸ w))⟩
  have n : σ.symm (ε ⟨h, b hb⟩) ≠ 0 := ((IsUnit.of_mul_eq_one ⟨h⁻¹, w768119 (sup_le_sup_left (w658033 le_top) _) hi⟩
    (Subtype.ext (mul_inv_cancel₀ h0))).map (σ.symm.toRingHom.comp ε)).ne_zero
  refine ⟨σ, y, fun a => ?_⟩
  obtain ⟨r, w⟩ := k a a.2
  convert A.v964276 (u ⟨_, mul_mem (pow_mem hl _) (sl a.2), w768119 (w321681 le_top) w⟩) ((u ⟨h, hb⟩).pow (r + 1)) (pow_ne_zero _ n) using 1
  · simp [h0]
  · refine eq_div_of_mul_eq (pow_ne_zero _ n) ?_
    rw [mul_comm, ← map_pow]
    exact (map_mul (σ.symm.toRingHom.comp ε) _ _).symm
theorem w766462 (ε : S →+* ℂ) (l : W.S j ≤ S) (o : W.v522024 O M (W.i j) S) (h : ∀ (σ : ℂ ≃+* ℂ) y, W.w300491 y (σ.symm.toRingHom.comp ε) →
    w704268 C σ M ∧ ∀ a ∈ S, W.w773707 σ M 1 a a) : ∃ y, W.w300491 y ε := by
  obtain ⟨σ, y, u⟩ := A.w023841 ε l o
  obtain ⟨y', w, m, c⟩ := (h σ y u).1.at o.1 u.v509008
  exact ⟨y', fun a => σ.apply_symm_apply (ε a) ▸ (h σ y u).2 a a.2 y y' w _ m c (u a)⟩
theorem w521351 {ε : S →+* ℂ} (h : W.w300491 y ε) : ∃ ε' : ↥(S ⊔ w220534 W.F O) →+* ℂ, ∀ y', W.w300491 y' ε → W.w300491 y' ε' := by
  have k := w809121 h.v509008 (sup_le h.le (w647731 (O := O) fun c _ => (A.w688498 h.v509008 c).v509008))
  refine ⟨_, fun y' h' => .v479243 (((k.v163401 _).v584265 h).symm ▸ h') fun ⟨_, c, m, rfl⟩ => ?_⟩
  exact (A.w688498 h.v509008 c).v584265 (k.v163401 le_sup_right ⟨_, c, m, rfl⟩) ▸ A.w688498 h'.v509008 c
theorem w704524 {ε : S →+* ℂ} (lv : w143928 M) (l : S ≤ W.v080436 M) (f : W.B O M (W.i j) ≤ S ⊔ w220534 W.F O) (h : W.w300491 y ε) :
    W.w300491 y' ε ↔ ∃ γ ∈ D.w499190 M, y' = w581521.v089970 γ y := by
  obtain ⟨ε', k⟩ := A.w521351 (O := ⊤) h
  exact ⟨fun h' => A.sep M _ _ y y' lv (A.w096560 j) ((k y h).v163401 (w813054.trans (w961491 f))) ((k y' h').v163401 _),
    fun ⟨γ, m, e⟩ a => e ▸ A.w444696 m (l a.2) (h a)⟩
end w706838
end w128585

theorem v749107 : v441779 := fun D C s K W l H N A j => by
  haveI := A.fin.1
  refine ⟨fun O M S ε => A.w023841 ε, fun ε => ⟨⟨fun ⟨y, h⟩ b a e => (h b).v584265 (e ▸ A.w289787 h.v509008 a), fun h => A.w766462 ε le_rfl
    (A.w065914 (w135425 (Nat.cast_ne_zero.2 A.fin.2.2.1.ne')) w218894 le_rfl le_sup_left) fun σ y u => ?_⟩, fun y y' =>
      A.w704524 w218894 (A.w936024 dvd_rfl) ((A.w225675 _).trans A.w112907)⟩, fun V M S ε r => ⟨fun h => A.w766462 ε r.le r.w955998 fun σ y u => ?_,
    fun y y' => A.w704524 r.w955998.1 r.w955998.2.1 r.full⟩⟩
  · have k : v050344 K σ := w338237 fun a => (σ.symm_apply_eq.1 ((u ⟨_, A.w011437 a⟩).v584265 (A.w289787 u.v509008 a))).symm.trans (h _ a rfl)
    exact ⟨A.w575726 k, fun a => A.w755668 k w218894⟩
  · have k : W.v869863 S σ := fun c m => (σ.symm_apply_eq.1 ((u ⟨_, m⟩).v584265 (A.w688498 u.v509008 c))).symm.trans (h _ c rfl)
    exact ⟨(r.w609940 σ).1 k, (r.w609940 σ).2 (.inl k)⟩

end w581521.w167885
