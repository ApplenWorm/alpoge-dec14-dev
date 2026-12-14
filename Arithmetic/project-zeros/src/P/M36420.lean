module

public import P.M09482
public import P.M29121
public import P.M68951

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace w920300.w687423
open w357961 w357961.w080701 w883580.Field

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : w865716 b c)

def w436026 (M' : ℕ) [NeZero M'] [NeZero ((G.q₀ : ℕ) ^ G.n)] (hM : G.M 0 = (G.q₀ : ℕ) ^ G.n * M') :
    w778835 D ((G.q₀ : ℕ) ^ G.n) × w778835 D M' ≃ w778835 D (G.M 0) :=
  w215969.w242101 _ _ _ hM.symm

def w923981 (M' : ℕ) [NeZero M'] [NeZero ((G.q₀ : ℕ) ^ G.n)] (hM : G.M 0 = (G.q₀ : ℕ) ^ G.n * M') :
    w131897 → w778835 D ((G.q₀ : ℕ) ^ G.n) :=
  fun ω => ((w436026 G M' hM).symm (w083008.top G 0 ω)).1

def w453373 (M' : ℕ) [NeZero M'] [NeZero ((G.q₀ : ℕ) ^ G.n)] (hM : G.M 0 = (G.q₀ : ℕ) ^ G.n * M') (j : ℕ) :
    w131897 → w778835 D M' :=
  fun ω => ((w436026 G M' hM).symm (w083008.top G j ω)).2

namespace w500415

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : w865716 b c)

theorem w568707 (hπ : ∀ k, G.π k = ((G.q₀ : ℕ) : 𝓞 L)) (M' : ℕ) [NeZero M'] [NeZero ((G.q₀ : ℕ) ^ G.n)]
    (hM : G.M 0 = (G.q₀ : ℕ) ^ G.n * M') (j : ℕ) (ω : w131897) :
    w083008.top G j ω = w436026 G M' hM (w164545 G (fun k => G.X k ω),
      w591178 G M' (fun k => G.X k ω) + w811915 G M' (G.w007812 j ω) (G.w065886 j ω)) := by
  funext d
  rw [v545724 G hπ, w436026, w215969.w832339]
  simp only [w164545, w591178, w811915, Pi.add_apply, ← Nat.cast_add, ZMod.val_natCast]
  obtain ⟨w, w381514⟩ : ∃ w, w = w967907 G (fun k => G.X k ω) d / (G.q₀ : ℕ) ^ G.n +
      (w810407 G * (G.w007812 j ω d).val + (G.q₀ : ℕ) ^ w246276 G * (G.w065886 j ω d).val) := ⟨_, rfl⟩
  rw [← w381514]
  have hL := Nat.mod_add_div (w967907 G (fun k => G.X k ω) d) ((G.q₀ : ℕ) ^ G.n)
  have hw := Nat.mod_add_div w M'
  have key : w967907 G (fun k => G.X k ω) d + (G.q₀ : ℕ) ^ G.n * w810407 G * (G.w007812 j ω d).val + G.S * (G.w065886 j ω d).val =
      w967907 G (fun k => G.X k ω) d % (G.q₀ : ℕ) ^ G.n + (G.q₀ : ℕ) ^ G.n * (w % M') + G.M 0 * (w / M') := by
    rw [hM, w650580]
    zify at hL hw w381514 ⊢
    linear_combination -hL - ((G.q₀ : ℕ) : ℤ) ^ G.n * hw - ((G.q₀ : ℕ) : ℤ) ^ G.n * w381514
  rw [key, Nat.cast_add _ (G.M 0 * (w / M')), Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]

theorem w515305 (hπ : ∀ k, G.π k = ((G.q₀ : ℕ) : 𝓞 L)) (M' : ℕ) [NeZero M'] [NeZero ((G.q₀ : ℕ) ^ G.n)]
    (hM : G.M 0 = (G.q₀ : ℕ) ^ G.n * M') (ω : w131897) : w923981 G M' hM ω = w164545 G (fun k => G.X k ω) := by
  unfold w923981
  rw [w568707 G hπ M' hM 0 ω, Equiv.symm_apply_apply]

theorem w253770 (hπ : ∀ k, G.π k = ((G.q₀ : ℕ) : 𝓞 L)) (M' : ℕ) [NeZero M'] [NeZero ((G.q₀ : ℕ) ^ G.n)]
    (hM : G.M 0 = (G.q₀ : ℕ) ^ G.n * M') (j : ℕ) (ω : w131897) :
    w453373 G M' hM j ω = w591178 G M' (fun k => G.X k ω) + w811915 G M' (G.w007812 j ω) (G.w065886 j ω) := by
  unfold w453373
  rw [w568707 G hπ M' hM j ω, Equiv.symm_apply_apply]

end w500415

theorem w932677 (hπ : ∀ k, G.π k = ((G.q₀ : ℕ) : 𝓞 L)) (hN : G.N = 2) (hn : 0 < G.n)
    (M' : ℕ) [NeZero M'] [NeZero ((G.q₀ : ℕ) ^ G.n)] (hM : G.M 0 = (G.q₀ : ℕ) ^ G.n * M') :
    w369767 (fun ω => (w923981 G M' hM ω, w453373 G M' hM 0 ω, w453373 G M' hM 1 ω,
      fun k : {k : Fin G.n // 1 ≤ k.1} => G.X k.1 ω)) := by
  classical
  have hM' := w500415.w246744 G hM
  have h1 := (w250976 (E := fun ω (k : Fin G.n) => G.X k ω)
    (E' := fun ω => (G.Z ω, G.R ω, fun i : Fin G.N => (G.w007812 i ω, G.w065886 i ω)))).mp G.w405995
  have h2 := (w250976 (E := G.Z)
    (E' := fun ω => (G.R ω, fun i : Fin G.N => (G.w007812 i ω, G.w065886 i ω)))).mp h1.2.1
  have h3 := (w250976 (E := G.R) (E' := fun ω (i : Fin G.N) => (G.w007812 i ω, G.w065886 i ω))).mp h2.2.1
  have w595136 : 0 < G.N := by omega
  have hN1 : 1 < G.N := by omega
  let w349374 : (Fin G.N → w778835 D G.w005243 × w778835 D G.B₀) → (w778835 D G.w005243 × w778835 D G.B₀) × (w778835 D G.w005243 × w778835 D G.B₀) :=
    fun f => (f ⟨0, w595136⟩, f ⟨1, hN1⟩)
  have hbij : Function.Bijective w349374 := by
    constructor
    · intro f g hfg
      funext i
      obtain ⟨v, w573381⟩ := i
      have hv' : v = 0 ∨ v = 1 := by omega
      rcases hv' with rfl | rfl
      · exact congrArg Prod.fst hfg
      · exact congrArg Prod.snd hfg
    · intro q
      refine ⟨fun i => if i.1 = 0 then q.1 else q.2, ?_⟩
      simp [w349374]
  have hcp : w369767 (v908891 (fun ω => (G.w007812 0 ω, G.w065886 0 ω)) (fun ω => (G.w007812 1 ω, G.w065886 1 ω))) :=
    w063112.w523873 h3.2.1 (Equiv.ofBijective w349374 hbij)
  obtain ⟨hc0, hc1, w413215⟩ := w250976.mp hcp
  have hV0 := w500415.w585560 G hn hM'.symm (R := G.w007812 0) (Z := G.w065886 0) hc0
  have hV1 := w500415.w585560 G hn hM'.symm (R := G.w007812 1) (Z := G.w065886 1) hc1
  have w052707 : Indep (fun ω => w500415.w811915 G M' (G.w007812 0 ω) (G.w065886 0 ω))
      (fun ω => w500415.w811915 G M' (G.w007812 1 ω) (G.w065886 1 ω)) :=
    w413215.mono (fun ω ω' e => by obtain ⟨w986238, w779527⟩ := Prod.mk.inj e; simp only [w986238, w779527])
      (fun ω ω' e => by obtain ⟨w986238, w779527⟩ := Prod.mk.inj e; simp only [w986238, w779527])
  have w528567 := w250976.mpr ⟨hV0, hV1, w052707⟩
  have w090455 : Indep (fun ω (k : Fin G.n) => G.X k ω) (v908891 (fun ω => w500415.w811915 G M' (G.w007812 0 ω) (G.w065886 0 ω))
      (fun ω => w500415.w811915 G M' (G.w007812 1 ω) (G.w065886 1 ω))) :=
    h1.2.2.mono (w063112.w656511 _) (fun ω ω' e => by
      have w694113 := congrArg (fun p => p.2.2) e
      have w986238 := congrFun w694113 ⟨0, w595136⟩
      have w779527 := congrFun w694113 ⟨1, hN1⟩
      obtain ⟨w698807, w310862⟩ := Prod.mk.inj w986238
      obtain ⟨w132305, w815833⟩ := Prod.mk.inj w779527
      simp only at w698807 w310862 w132305 w815833
      simp only [v908891, w698807, w310862, w132305, w815833])
  let cF : (∀ k : Fin G.n, w778835 D (G.w990750 k)) → w778835 D M' :=
    fun x d => ((w500415.w162387 G x d / (G.q₀ : ℕ) ^ G.n : ℕ) : ZMod M')
  have w800729 := Indep.w381272 w528567 w090455.symm fun x => Equiv.addRight (cF x, cF x)
  have w394419 : w369767 (fun ω => w500415.w034931 G (fun k : Fin G.n => G.X k ω)) :=
    h1.1.comp (w904530 _ (w500415.w744121 G hn))
  have hind := w800729.2.symm.mono (Y := fun ω => w500415.w034931 G (fun k : Fin G.n => G.X k ω))
    (fun ω ω' e => congrArg (w500415.w034931 G) e) (w063112.w656511 _)
  have hP := w250976.mpr ⟨w394419, w800729.1, hind⟩
  let w630058 : (w778835 D ((G.q₀ : ℕ) ^ G.n) × (∀ k : {k : Fin G.n // 1 ≤ k.1}, w778835 D (G.w990750 k.1))) ×
      (w778835 D M' × w778835 D M') ≃ w778835 D ((G.q₀ : ℕ) ^ G.n) × w778835 D M' × w778835 D M' ×
        (∀ k : {k : Fin G.n // 1 ≤ k.1}, w778835 D (G.w990750 k.1)) :=
    { toFun := fun q => (q.1.1, q.2.1, q.2.2, q.1.2)
      invFun := fun q => ((q.1, q.2.2.2), (q.2.1, q.2.2.1))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hU := w063112.w523873 hP w630058
  have heq : (fun ω => (w923981 G M' hM ω, w453373 G M' hM 0 ω, w453373 G M' hM 1 ω,
      fun k : {k : Fin G.n // 1 ≤ k.1} => G.X k.1 ω)) = fun ω => w630058 (v908891
        (fun ω => w500415.w034931 G (fun k : Fin G.n => G.X k ω))
        (fun ω => (Equiv.addRight (cF fun k : Fin G.n => G.X k ω, cF fun k : Fin G.n => G.X k ω))
          ((v908891 (fun ω => w500415.w811915 G M' (G.w007812 0 ω) (G.w065886 0 ω))
            (fun ω => w500415.w811915 G M' (G.w007812 1 ω) (G.w065886 1 ω))) ω)) ω) := by
    funext ω
    have hc : w500415.w591178 G M' (fun k => G.X k ω) = cF fun k : Fin G.n => G.X k ω := by
      funext d
      simp only [w500415.w591178, cF, w500415.w259584]
    have he : w500415.w164545 G (fun k => G.X k ω) = (w500415.w034931 G fun k : Fin G.n => G.X k ω).1 := by
      funext d
      simp only [w500415.w164545, w500415.w259584]
      rfl
    rw [w500415.w515305 G hπ M' hM, w500415.w253770 G hπ M' hM, w500415.w253770 G hπ M' hM, hc, he]
    simp only [w630058, Equiv.coe_fn_mk, v908891, Equiv.coe_addRight, Prod.mk_add_mk, add_comm]
    rfl
  rw [heq]
  exact hU

end w920300.w687423
