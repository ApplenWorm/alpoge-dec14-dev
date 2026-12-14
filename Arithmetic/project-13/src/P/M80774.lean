import P.M84298
import P.M90144
import P.M34780

section

noncomputable section
namespace w439130.w000119.v692232
open w357961 w357961.w560388.w846893 MvPolynomial

def w501476 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ) (S : Type) [CommRing S] [Algebra K S]
    (φ : v129527 K (w158898 3 (m + 1)) →ₐ[K] S) (θ : WittVector p K) (e : ℕ),
    w300491.map (φ : v129527 K (w158898 3 (m + 1)) →+* S) (w699512 p K m θ e) =
      w548559.v089970 (w694062 θ)
        ![w300491.map (φ : v129527 K (w158898 3 (m + 1)) →+* S) (w317477 p (w158898 3 (m + 1)) K) 1 ^ e *
            w300491.map (φ : v129527 K (w158898 3 (m + 1)) →+* S) (w317477 p (w158898 3 (m + 1)) K) 2,
          w300491.map (φ : v129527 K (w158898 3 (m + 1)) →+* S) (w317477 p (w158898 3 (m + 1)) K) 0]

def w246978 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] [Infinite K] (m q : ℕ)
    (θ : Fin q → WittVector p K) (μ₁ μ₂ T : ℕ) (Q : v129527 K (w158898 2 (m + 1))),
    w548559.v052606 (fun v => w694062 (θ v)) m μ₁ μ₂ T (rename (fun v : v973332 (w158898 2 (m + 1)) => v.1) Q) →
    ∀ (v : Fin q) (e : ℕ), ¬ p ∣ e → ∀ (I : v174850 (w158898 2 (m + 1))) (a : v174850 (w158898 3 (m + 1))),
      a ∈ (ev K _ (w699512 p K m (θ v) e) (D p K I Q)).support →
      μ₁ * e - (μ₂ + 2 * T * e) - (e + m + 1) * w295993.wt p I ≤ a (v514491 m)

def w611856 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (a : v174850 (w158898 2 (m + 1))),
    v957260 p 1 a = (Finsupp.weight (w548559.w765952 p) (a.mapDomain fun v : v973332 (w158898 2 (m + 1)) => v.1) :
            ℝ) / (p : ℝ) ^ m

def w144068 : Prop := ∀ q c m l : ℕ, w343242 2 q c m l → w647950 q (c + 2) m l

end w439130.w000119.v692232

end

end

section

noncomputable section
namespace w439130.w000119.v692232
open w357961 w357961.w560388.w846893 MvPolynomial

def w490031 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m q : ℕ) (θ : Fin q → WittVector p K) (r : ℕ)
      (l T s : ℝ)
    (P : v129527 K (w158898 2 (m + 1))) (I : v174850 (w158898 2 (m + 1))),
    P ∈ w922033 p K m θ r l T s → 2 * (m + 1) * v957260 p 1 I ≤ T →
        D p K I P ∈ w922033 p K m θ r l T (s + 1)

def w204510 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m q : ℕ) (θ : Fin q → WittVector p K) (r : ℕ)
      (l T s : ℝ)
    (P : v129527 K (w158898 2 (m + 1))), P ∈ w922033 p K m θ r l T s → P ≠ 0 →
    ∃ (P₁ : v129527 K (w158898 2 (m + 1))) (γ : ℝ), P₁ ≠ 0 ∧ P₁ ∈ w922033 p K m θ r l T s ∧
        P₁ ∈ w548977 p _ K 1 γ

def w874774 : Prop :=
  ∀ q s m l κ : ℕ, w647950 q s m l → w311432 m (2 * (8 * (m + 1) ^ 2 * (l + s))) κ →
    w149250 q (s + 1) l m κ

end w439130.w000119.v692232

end

end

section

namespace w439130.w000119.v692232

theorem w151361 (hA : w144068) (hC : w874774)
    (w570170 : ∀ q l : ℕ, w343242 2 q (w606390 q) (w671148 q l) l)
    (w655704 : ∀ m N : ℕ, 2 * m + 3 ≤ N → w311432 m N ((N + 1) ^ (4 * m + 2))) (q : ℕ) :
    w316428 q (w697493 q) (w671148 q) (w195883 q) := fun l =>
  hC q (w606390 q + 2) (w671148 q l) l (w195883 q l)
      (hA q (w606390 q) (w671148 q l) l (w570170 q l))
    (w655704 _ _ (by nlinarith [Nat.zero_le ((w671148 q l + 1) ^ 2 * (l + w606390 q))]))

end w439130.w000119.v692232

end

section

noncomputable section
namespace w439130.w000119.v692232
open w357961 w357961.w560388.w846893 MvPolynomial

namespace w501476

theorem w660550 {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {σ : Type} {S : Type} [CommRing S]
    [Algebra K S]
    (φ : MvPolynomial σ K →ₐ[K] S) (θ : WittVector p K) :
    WittVector.map (φ : MvPolynomial σ K →+* S) (WittVector.map (C : K →+* MvPolynomial σ K) θ) =
      WittVector.map (algebraMap K S) θ := by
  ext n
  simp only [WittVector.map_coeff, RingHom.coe_coe]
  rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]

end w501476

theorem w578031 : w501476 := by
  intro p _ K _ m S _ _ φ θ e
  funext i
  fin_cases i
  · simp [w699512, w694062, w548559.v089970, w548559.w220534, Matrix.mulVec, dotProduct, w300491.map,
        Fin.sum_univ_two]
  · simp [w699512, w694062, w548559.v089970, w548559.w220534, Matrix.mulVec, dotProduct, w300491.map,
        Fin.sum_univ_two,
      w501476.w660550]
    ring

end w439130.w000119.v692232

end

end

section

noncomputable section
namespace w439130.w000119.v692232
open w357961 w357961.w560388.w846893 MvPolynomial

namespace w246978

theorem w374441 {A : Type} [CommRing A] (θ : A) :
    w694062 θ * !![-θ, 1; 1, 0] = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [w694062]

end w246978

theorem w458022 (hF : w501476) : w246978 := by
  intro p _ K _ _ _ m q θ μ₁ μ₂ T Q hP v e he I a ha
  have : Infinite (w295993.w478944 K m) :=
    Infinite.of_injective _ (algebraMap K (w295993.w478944 K m)).injective
  refine w295993.w178593 ?_ ha
  have w713276 : ∀ l : Fin 3, l ≠ 1 → (⟨(l, 0), Nat.succ_pos m⟩ : v973332 (w158898 3 (m + 1))) ≠ v514491 m :=
    fun l hl h => hl (congrArg (fun w : v973332 (w158898 3 (m + 1)) => w.1.1) h)
  rw [w968919, hF p K m _ (w295993.w338200 K m) (θ v) e]
  refine w295993.w410239 hP v (w246978.w374441 (θ v)) he ?_ ?_ ?_ I
  · rw [w295993.w349697]; exact w295993.w048987
  · rw [w295993.w349697]; exact w295993.w495383 (w713276 2 (by decide))
  · rw [w295993.w349697]; exact w295993.w495383 (w713276 0 (by decide))

end w439130.w000119.v692232

end

end

section

noncomputable section
namespace w439130.w000119.v692232
open w357961 w357961.w560388.w846893 MvPolynomial

theorem w987830 : w611856 := by
  intro p _ m a
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul])]
  simp only [v957260, w269440, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [w548559.w765952, smul_eq_mul, nsmul_eq_mul, Pi.one_apply, Nat.cast_mul, Nat.cast_pow,
      pow_succ]
  field_simp

end w439130.w000119.v692232

end

end

section

noncomputable section
namespace w439130.w000119.v692232
open w357961 w357961.w560388.w846893 MvPolynomial

theorem w974514 (hL : w246978) (hD : w611856) : w144068 := by
  intro q c m l hc p _ K _ _ _ θ r T hr hT
  obtain ⟨P, hP⟩ := hc p (T * p ^ m) (Nat.mul_le_mul_right _ hT) K (fun v => w694062 (θ v))
  obtain ⟨Q, rfl⟩ := w295993.w017704 hP.supp
  have hq : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have w404670 : (0 : ℝ) ≤ T * (p : ℝ) ^ m := by positivity
  refine ⟨Q, fun h => hP.ne (by rw [h, map_zero]), ?_⟩
  simp only [w922033, Submodule.mem_inf, Submodule.mem_iInf]
  refine ⟨w606670.2 fun a ha => ?_, fun v e he w270717 => ?_⟩
  · have hinj : Function.Injective fun v : v973332 (w158898 2 (m + 1)) => v.1 := Subtype.val_injective
    have h := hP.deg _ (by rw [support_rename_of_injective hinj]; exact
                             Finset.mem_image_of_mem _ ha)
    rw [hD, div_le_iff₀ hq]
    refine (Nat.cast_le.2 h).trans ?_
    push_cast
    nlinarith
  · simp only [w579027, Submodule.mem_iInf, Submodule.mem_comap]
    intro I
    refine (mem_restrictSupport_iff K).2 fun a ha => ?_
    have h := hL p K m q θ _ _ _ Q hP v e (Nat.not_dvd_of_pos_of_lt he (w270717.trans_lt hr)) I a ha
    rw [tsub_le_iff_right, tsub_le_iff_right] at h
    have h' := (Nat.cast_le (α := ℝ)).2 h
    push_cast at h'
    have hce : (0 : ℝ) ≤ T * (p : ℝ) ^ m * (c * (e - 1)) :=
      mul_nonneg w404670 (mul_nonneg (Nat.cast_nonneg c) (sub_nonneg.2 (Nat.one_le_cast.2 he)))
    change (_ : ℝ) ≤ _
    rw [w295993.w846341, le_div_iff₀ hq, sub_mul, mul_assoc _ (_ / _),
        div_mul_cancel₀ _ hq.ne']
    push_cast
    nlinarith

end w439130.w000119.v692232

end

end

section

noncomputable section
namespace w439130.w000119.v692232
open w357961 w357961.w560388.w846893 MvPolynomial

namespace w490031

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ}

theorem w715593 {θ : WittVector p K} {e : ℕ} {g : ℝ} {P : v129527 K (w158898 2 (m + 1))}
    (h : P ∈ w579027 p K m θ e g) (I : v174850 (w158898 2 (m + 1))) :
    D p K I P ∈ w579027 p K m θ e (g - (e + m + 1) * v957260 p 1 I) := by
  simp only [w579027, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.coe_comp,
      Function.comp_apply,
    AlgHom.toLinearMap_apply] at h ⊢
  intro J
  rw [← Module.End.mul_apply, w934202, LinearMap.sum_apply, map_sum]
  refine Submodule.sum_mem _ fun L hL => ?_
  rw [LinearMap.smul_apply, map_smul]
  refine Submodule.smul_mem _ _ ?_
  have w795580 : v957260 p 1 L = v957260 p 1 J + v957260 p 1 I := by
    have w895881 : w731930 p L = w731930 p J + w731930 p I := by simpa using hL
    simp only [w723958, w895881, Pi.add_apply, Nat.cast_add, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  have hL' := h L
  rw [w755000, mem_restrictSupport_iff] at hL' ⊢
  intro a ha
  refine le_trans (le_of_eq ?_) (Set.mem_ofPred_eq ▸ hL' ha)
  rw [w795580]; ring

end w490031

open w490031 in
theorem w961674 : w490031 := by
  intro p _ K _ m q θ r l T s P I hP hI
  have hI0 : 0 ≤ v957260 p 1 I := w073840 (fun _ => zero_le_one) I
  have hT : 0 ≤ T := le_trans (by positivity) hI
  simp only [w922033, Submodule.mem_inf, Submodule.mem_iInf] at hP ⊢
  obtain ⟨hd, w573381⟩ := hP
  refine ⟨?_, fun v e he w270717 => ?_⟩
  · have h := w780248 I hd
    rw [w606670] at h ⊢
    intro a ha
    refine (h a ha).trans ?_
    nlinarith
  · have h := w715593 (w573381 v e he w270717) I
    simp only [w579027, Submodule.mem_iInf, Submodule.mem_comap] at h ⊢
    intro J
    have w513829 := h J
    rw [w755000, mem_restrictSupport_iff] at w513829 ⊢
    intro a ha
    refine le_trans ?_ (Set.mem_ofPred_eq ▸ w513829 ha)
    have w681963 : (1 : ℝ) ≤ e := by exact_mod_cast he
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have h1 : (e : ℝ) + m + 1 ≤ 2 * (m + 1) * e := by nlinarith
    have h2 : ((e : ℝ) + m + 1) * v957260 p 1 I ≤ 2 * (m + 1) * e * v957260 p 1 I :=
        mul_le_mul_of_nonneg_right h1 hI0
    have h3 : 2 * (m + 1) * v957260 p 1 I * e ≤ T * e := mul_le_mul_of_nonneg_right hI (by linarith)
    nlinarith

end w439130.w000119.v692232

end

end

section

noncomputable section
namespace w439130.w000119.v692232
open w357961 w357961.w560388.w846893 MvPolynomial

namespace w874774

theorem v381339 {m : ℕ} {x : ℝ} (hx : x ≤ 2 * (2 * (m : ℝ)) + 1 + 2) :
    2 * ((m : ℝ) + 1) * x ≤ 8 * ((m : ℝ) + 1) ^ 2 := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have := mul_le_mul_of_nonneg_left hx (by positivity : (0 : ℝ) ≤ 2 * ((m : ℝ) + 1))
  nlinarith

end w874774

theorem w103239 : ∀ (_ : w490031) (_ : w204510), w874774 := by
  intro hD hI q s m l κ hm hκ p _ K _ _ _ θ r _ hr hp
  obtain ⟨P, hP0, hP⟩ := hm p K θ r (8 * (m + 1) ^ 2) hr (by nlinarith)
  obtain ⟨P₁, γ, h0, h1, hγ⟩ := hI p K m q θ r _ _ _ P hP hP0
  have w054075 : γ ≤ (2 * (8 * (m + 1) ^ 2 * (l + s)) : ℕ) := by
    obtain ⟨a, ha⟩ := support_nonempty.2 h0
    have := w606670.1 (Submodule.mem_inf.1 h1).1 a ha
    rw [w423200.1 hγ a ha] at this
    push_cast at this ⊢
    exact this
  obtain ⟨h, δ, w767044, hh, hδ, w060340⟩ := hκ p hp K P₁ γ h0 hγ w054075
  refine ⟨h, δ, w767044, hh, hδ, ?_⟩
  refine Submodule.span_mono ?_ (w202732 hγ (w952297 (fun _ => Nat.succ_pos m) hh) w060340)
  rintro _ ⟨I, hIc, A, hA, rfl⟩
  refine ⟨_, ?_, A, hA, rfl⟩
  have w468990 := hD p K m q θ r _ _ _ P₁ I h1 (by
    push_cast at hIc ⊢
    exact w874774.v381339 hIc)
  simpa using w468990

end w439130.w000119.v692232

end

end

section

namespace w439130.w000119.v692232

def w335370 : Prop :=
  ∀ q : ℕ, 8 * (q + 1) * 2 ≤ 2 ^ w030278 q ∧ 8 * (q + 1) * 2 * 2 ^ 2 * 2 ^ ((w030278 q + 1) * 2) ≤
      2 ^ w521774 q

end w439130.w000119.v692232

end

section

namespace w439130.w000119.v692232

namespace w335370

theorem w013486 (q : ℕ) : q + 1 ≤ 2 ^ q := Nat.lt_two_pow_self

end w335370

theorem w500101 : w335370 := by
  intro q
  have h := w335370.w013486 q
  unfold w030278 w521774
  constructor
  · calc 8 * (q + 1) * 2 = 16 * (q + 1) := by ring
      _ ≤ 16 * 2 ^ q := Nat.mul_le_mul_left 16 h
      _ = 2 ^ (q + 4) := by ring
  · calc 8 * (q + 1) * 2 * 2 ^ 2 * 2 ^ ((q + 4 + 1) * 2) = (q + 1) * 2 ^ (2 * q + 16) := by ring
      _ ≤ 2 ^ q * 2 ^ (2 * q + 16) := Nat.mul_le_mul_right _ h
      _ = 2 ^ (3 * q + 16) := by ring

end w439130.w000119.v692232

end
