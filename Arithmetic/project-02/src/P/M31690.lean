import P.M98045
import P.M34322
import P.M06580

namespace w439130.w902588.w647378.w753944

open w439130.w902588

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [w030724 Ω F]

noncomputable def lift (hP : v436139) (X : Frame Ω F) (p : Derivation ℤ Ω Ω × F) :
    Derivation ℤ F F :=
  ((hP Ω F X).1 p.1 p.2).exists.choose

theorem v505094 (hP : v436139) (X : Frame Ω F) (p : Derivation ℤ Ω Ω × F) :
    w076961 p.1 (lift hP X p) ∧ lift hP X p X.x = p.2 :=
  ((hP Ω F X).1 p.1 p.2).exists.choose_spec

theorem w878648 (hP : v436139) (X : Frame Ω F) {d : Derivation ℤ Ω Ω} {a : Derivation ℤ F F}
    (h : w076961 d a) : a = lift hP X (d, a X.x) :=
  ((hP Ω F X).1 d (a X.x)).unique ⟨h, rfl⟩ (v505094 hP X (d, a X.x))

noncomputable def w858172 (hP : v436139) (X : Frame Ω F) :
    (Derivation ℤ Ω Ω × F) →ₗ[Ω] Derivation ℤ F F where
  toFun := lift hP X
  map_add' p q := by
    refine ((hP Ω F X).1 (p.1 + q.1) (p.2 + q.2)).unique (v505094 hP X (p + q))
      ⟨fun z => ?_, ?_⟩
    · rw [Derivation.add_apply, (v505094 hP X p).1 z, (v505094 hP X q).1 z,
        Derivation.add_apply, map_add]
    · rw [Derivation.add_apply, (v505094 hP X p).2, (v505094 hP X q).2]
  map_smul' c p := by
    show lift hP X (c • p) = c • lift hP X p
    refine ((hP Ω F X).1 (c • p.1) (c • p.2)).unique (v505094 hP X (c • p))
      ⟨fun z => ?_, ?_⟩
    · rw [Derivation.smul_apply, (v505094 hP X p).1 z, Derivation.smul_apply, Algebra.smul_def,
        smul_eq_mul, map_mul]
    · rw [Derivation.smul_apply, (v505094 hP X p).2]

def w376551 (hL : w325526) : Submodule Ω (Derivation ℤ F F) where
  carrier := {a | ∀ Q : w877358 Ω F, Q.v494659 0 (a Q.v901826)}
  add_mem' {a b} ha hb Q := by
    rw [Derivation.add_apply]
    exact hL.w252861 Ω F Q 0 _ _ (ha Q) (hb Q)
  zero_mem' Q := by
    rw [Derivation.zero_apply]
    exact Q.w919951 0
  smul_mem' c a ha Q := by
    rw [Derivation.smul_apply, Algebra.smul_def]
    simpa using Q.w058150 hL.w633397 (Q.w133803 hL.w041664 c) (ha Q)

variable [Algebra ℂ Ω]

noncomputable def w140197 (hL : w325526) (hP : v436139) (X : Frame Ω F) :
    Submodule Ω (w664705 Ω × F) :=
  (w376551 hL).comap ((w858172 hP X).comp ((w664705 Ω).subtype.prodMap LinearMap.id))

theorem w420307 (hL : w325526) (hP : v436139) (X : Frame Ω F) (p : w664705 Ω × F) :
    p ∈ w140197 hL hP X ↔ lift hP X ((p.1 : Derivation ℤ Ω Ω), p.2) ∈ w376551 (Ω := Ω) (F := F) hL :=
  Iff.rfl

omit [Algebra ℂ Ω] in
theorem w438909 (hL : w325526) (hP : v436139) (X : Frame Ω F) {f : F}
    (hf : f ∈ X.R (-1) 0) : lift hP X (0, f) ∈ w376551 (Ω := Ω) (F := F) hL := by
  set e : Derivation ℤ F F := f • X.D.restrictScalars ℤ with w878028
  have he : w076961 (0 : Derivation ℤ Ω Ω) e := fun c => by simp [e]
  have hex : e X.x = f := by simp [e, X.hD]
  have h := w878648 hP X he
  rw [hex] at h
  rw [← h]
  intro Q
  have hz := Q.w768506 hL.w477299
  obtain ⟨-, hK⟩ := X.w992032 hL.w041664 hL.w348956 hL.w302471 hL.w381394 Q hz
  have w606310 := (hL.w335429 Ω F _ f).mp hf Q
  simp only [Finsupp.smul_apply, add_zero, smul_eq_mul, neg_one_mul, neg_neg, hK] at w606310
  have h2 := Q.w058150 hL.w633397 w606310 (Or.inr le_rfl : Q.v494659 (Q.v121985 (X.D Q.v901826)) (X.D Q.v901826))
  simpa [e] using h2

theorem w931496 (hL : w325526) (hP : v436139) (X : Frame Ω F)
    [Module.Finite Ω (w664705 Ω)] [Module.Finite Ω (w140197 hL hP X)]
    (θ : Derivation ℤ Ω Ω →ₗ[Ω] X.R 2 0 →ₗ[Ω] Ω)
    (hθ : ∀ d, θ d = 0 ↔ ∃ a, w076961 d a ∧ ∀ P : w877358 Ω F, P.v494659 0 (a P.v901826)) :
    Module.finrank Ω (LinearMap.ker (θ.domRestrict (w664705 Ω))) +
      Module.finrank Ω (X.R (-1) 0) ≤ Module.finrank Ω (w140197 hL hP X) := by
  set fs : w140197 hL hP X →ₗ[Ω] w664705 Ω :=
    (LinearMap.fst Ω (w664705 Ω) F).comp (w140197 hL hP X).subtype with w596599
  have hrn := LinearMap.finrank_range_add_finrank_ker fs
  have h1 : LinearMap.ker (θ.domRestrict (w664705 Ω)) ≤ LinearMap.range fs := by
    intro d hd
    rw [LinearMap.mem_ker, LinearMap.domRestrict_apply] at hd
    obtain ⟨a, ha, hreg⟩ := (hθ d).mp hd
    refine ⟨⟨(d, a X.x), ?_⟩, rfl⟩
    rw [w420307, ← w878648 hP X ha]
    exact hreg
  set j : X.R (-1) 0 →ₗ[Ω] w140197 hL hP X :=
    ((LinearMap.inr Ω (w664705 Ω) F).comp (X.R (-1) 0).subtype).codRestrict (w140197 hL hP X)
      (fun f => w438909 hL hP X f.2) with hj
  have w253186 : Function.Injective j := by
    intro f f' h
    have := congrArg (fun p : w140197 hL hP X => p.1.2) h
    exact Subtype.ext this
  have h2 : LinearMap.range j ≤ LinearMap.ker fs := by
    rintro _ ⟨f, rfl⟩
    rfl
  have h3 := Submodule.finrank_mono h1
  have h4 := Submodule.finrank_mono h2
  rw [LinearMap.finrank_range_of_inj w253186] at h4
  omega

theorem w098469 (hL : w325526) (hP : v436139) (hD : w723644) (X : Frame Ω F)
    {m n : ℕ} {c : ℕ × ℕ → Ω} {x y : F} {P : w877358 Ω F} (hX : X.x = x)
    (w618899 : w486150 F m n c x y P) (hmn : m.Coprime n) (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hgm : 2 * w236986 Ω F ≤ m) (hgn : 2 * w236986 Ω F ≤ n)
    (halg : Algebra.IsAlgebraic (IntermediateField.adjoin ℂ (c '' v746011 m n)) Ω) :
    Module.Finite Ω (w140197 hL hP X) ∧
      Module.finrank Ω (w140197 hL hP X) + 2 * w236986 Ω F ≤ m + n + 3 := by
  have hxm := w618899.pole.1
  have w286368 := w618899.pole.2
  have hx0 : x ≠ 0 := fun h => by rw [h, P.v511322] at hxm; omega
  have hy0 : y ≠ 0 := fun h => by rw [h, P.v511322] at w286368; omega
  have w083233 : ∀ (Q : w877358 Ω F) (k : ℕ), Q.v494659 0 (k : F) := fun Q k => by
    simpa using Q.w133803 hL.w041664 (k : Ω)
  set L1 := w169090 Ω (Finsupp.single P ((m + 1 : ℕ) : ℤ)) with w831488
  set L2 := w169090 Ω (Finsupp.single P ((n + 1 : ℕ) : ℤ)) with hL2
  set w556393 := w169090 Ω (Finsupp.single P ((m + n : ℕ) : ℤ)) with w643367
  have hmem : ∀ (d : Derivation ℤ Ω Ω) (a : Derivation ℤ F F), w076961 d a → a ∈ w376551 (Ω := Ω) (F := F) hL →
      a x ∈ L1 ∧ a y ∈ L2 ∧ (n : F) * y * a x - (m : F) * x * a y ∈ w556393 := by
    intro d a hl hreg
    refine ⟨(hL.w335429 Ω F _ _).mpr fun Q => ?_, (hL.w335429 Ω F _ _).mpr fun Q => ?_,
      (hL.w335429 Ω F _ _).mpr fun Q => ?_⟩ <;> by_cases hQ : Q = P
    · subst hQ
      rw [Finsupp.single_eq_same]
      exact Q.w826404 (by push_cast; omega) (w404452 hL hl Q (hreg Q) hx0 hxm)
    · rw [Finsupp.single_eq_of_ne hQ, neg_zero]
      exact w633612 hL hl Q (hreg Q) (w618899.reg Q hQ).1
    · subst hQ
      rw [Finsupp.single_eq_same]
      exact Q.w826404 (by push_cast; omega) (w404452 hL hl Q (hreg Q) hy0 w286368)
    · rw [Finsupp.single_eq_of_ne hQ, neg_zero]
      exact w633612 hL hl Q (hreg Q) (w618899.reg Q hQ).2
    · subst hQ
      rw [Finsupp.single_eq_same]
      exact Q.w826404 (by push_cast; omega) (w031220 hL hl Q (hreg Q) hx0 hy0 hxm w286368)
    · rw [Finsupp.single_eq_of_ne hQ, neg_zero]
      have hxQ := (w618899.reg Q hQ).1
      have w879846 := (w618899.reg Q hQ).2
      have h1 := Q.w058150 hL.w633397 (Q.w058150 hL.w633397 (w083233 Q n) w879846)
        (w633612 hL hl Q (hreg Q) hxQ)
      have h2 := Q.w058150 hL.w633397 (Q.w058150 hL.w633397 (w083233 Q m) hxQ)
        (w633612 hL hl Q (hreg Q) w879846)
      simp only [add_zero] at h1 h2
      exact Q.w305260 hL.w633397 hL.w252861 h1 h2
  let w496120 : Derivation ℤ F F →ₗ[Ω] F :=
    { toFun := fun a => a y, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let w321399 : w140197 hL hP X →ₗ[Ω] F × F :=
    LinearMap.prod ((LinearMap.snd Ω (w664705 Ω) F).comp (w140197 hL hP X).subtype)
      (w496120.comp ((w858172 hP X).comp (((w664705 Ω).subtype.prodMap LinearMap.id).comp
        (w140197 hL hP X).subtype)))
  have w358223 : ∀ p : w140197 hL hP X, w321399 p = (p.1.2, lift hP X ((p.1.1 : Derivation ℤ Ω Ω), p.1.2) y) :=
    fun p => rfl
  have hx : ∀ p : w140197 hL hP X, lift hP X ((p.1.1 : Derivation ℤ Ω Ω), p.1.2) x = p.1.2 :=
    fun p => hX ▸ (v505094 hP X _).2
  have w660186 : ∀ p : w140197 hL hP X, w321399 p ∈ L1.prod L2 := by
    intro p
    rw [w358223, Submodule.mem_prod]
    obtain ⟨h1, h2, -⟩ := hmem _ _ (v505094 hP X _).1 ((w420307 hL hP X p.1).mp p.2)
    exact ⟨hx p ▸ h1, h2⟩
  let Ψ := w321399.codRestrict (L1.prod L2) w660186
  have hinj : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro p hp
    have hp' : w321399 p = 0 := congrArg Subtype.val hp
    rw [w358223, Prod.mk_eq_zero] at hp'
    obtain ⟨w029106, hay⟩ := hp'
    set a := lift hP X ((p.1.1 : Derivation ℤ Ω Ω), p.1.2)
    have hax : a x = 0 := (hx p).trans w029106
    have hsum := w260064 (v505094 hP X ((p.1.1 : Derivation ℤ Ω Ω), p.1.2)).1 w618899.eq hax hay
    have hc := w033587 hL P hx0 hy0 hmn hxm w286368 _ hsum
    have w579870 := v199254 hD _ halg _ p.1.1.2 (by
      rintro _ ⟨q, hq, rfl⟩
      exact hc q hq)
    exact Subtype.ext (Prod.ext (Subtype.ext w579870) w029106)
  have w179759 : Module.Finite Ω L1 := hL.w581873 Ω F _
  have w671499 : Module.Finite Ω L2 := hL.w581873 Ω F _
  have w630504 : Module.Finite Ω (L1.prod L2) := Module.Finite.equiv (Submodule.prodEquiv L1 L2).symm
  have w045833 : Module.Finite Ω (w140197 hL hP X) := Module.Finite.of_injective Ψ hinj
  refine ⟨w045833, ?_⟩
  obtain ⟨u, hu, hu'⟩ := w735181 hL P (N := m) (by omega)
  have w713276 : LinearMap.range Ψ ≠ ⊤ := by
    intro htop
    have w616338 : (⟨(u, 0), Submodule.mem_prod.mpr ⟨hu, L2.zero_mem⟩⟩ : L1.prod L2) ∈
        LinearMap.range Ψ := htop ▸ Submodule.mem_top
    obtain ⟨p, hp⟩ := w616338
    have hp' : w321399 p = (u, 0) := congrArg Subtype.val hp
    rw [w358223, Prod.mk.injEq] at hp'
    obtain ⟨hf, hay⟩ := hp'
    obtain ⟨-, -, h3⟩ := hmem _ _ (v505094 hP X _).1 ((w420307 hL hP X p.1).mp p.2)
    rw [hay, hx p, hf, mul_zero, sub_zero] at h3
    have w456717 := (hL.w335429 Ω F _ _).mp h3 P
    rw [Finsupp.single_eq_same] at w456717
    have hu0 : u ≠ 0 := fun h => hu' (Or.inl h)
    have w074567 : P.v121985 u < -m := by
      by_contra h
      exact hu' (Or.inr (by omega))
    have hcz : CharZero Ω := (inferInstance : w030724 Ω F).w734117
    have w143865 : (n : Ω) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have w728137 : (n : F) * y * u = algebraMap Ω F (n : Ω) * (y * u) := by
      rw [map_natCast, mul_assoc]
    rw [w728137] at w456717
    rcases w456717 with h | h
    · rw [← w728137] at h
      simp [hy0, hu0, show (n : F) ≠ 0 from by
        rw [← map_natCast (algebraMap Ω F)]; exact (map_ne_zero _).mpr w143865] at h
    · rw [P.w107207 hL.w633397 hL.w041664 w143865, hL.w633397 Ω F P y u hy0 hu0, w286368] at h
      push_cast at h
      omega
  have hlt := Submodule.finrank_lt w713276
  rw [LinearMap.finrank_range_of_inj hinj, (Submodule.prodEquiv L1 L2).finrank_eq,
    Module.finrank_prod] at hlt
  have hr1 : (Module.finrank Ω L1 : ℤ) = (m + 1 : ℕ) + 1 - w236986 Ω F :=
    w211043 hL P (by push_cast; omega)
  have w367731 : (Module.finrank Ω L2 : ℤ) = (n + 1 : ℕ) + 1 - w236986 Ω F :=
    w211043 hL P (by push_cast; omega)
  omega

end w439130.w902588.w647378.w753944
