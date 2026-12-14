import P.M92821
import P.M78129

set_option autoImplicit false
noncomputable section
namespace w957154.T
open MvPolynomial Filter w848704 w957154.A
open w955610 (w001567 v159054 v343061 Over w082618)

section
variable {Ω k ι : Type} [Field Ω] [Algebra ℂ Ω] [Field k] [Algebra ℂ k] {O : ValuationSubring Ω} (ρ : O →+* k)
def w392597 : Prop := Function.Surjective ρ ∧ (∀ a, ρ a = 0 ↔ O.valuation a < 1) ∧ ∀ c : ℂ, ∃ h : algebraMap ℂ Ω c ∈ O, ρ ⟨_, h⟩ = algebraMap ℂ k c
def w452652 (y : ι → Ω) (j : ι) (z : ι → k) : Prop := y j ≠ 0 ∧ ∃ h : ∀ i, y i / y j ∈ O, z = fun i => ρ ⟨_, h i⟩
end
def w411425 : Prop := ∀ (Ω : Type) [Field Ω] [Algebra ℂ Ω] (O : ValuationSubring Ω), (Over ℂ O → ∃ (k : Type) (_ : Field k) (_ : Algebra ℂ k) (ρ : O →+* k), w392597 ρ) ∧
  ∀ (k ι : Type) [Field k] [Algebra ℂ k] [Fintype ι] (ρ : O →+* k), w392597 ρ → (∀ y : ι → Ω, y ≠ 0 → ∃ j z, w452652 ρ y j z) ∧ ∀ y : ι → O, w082618 O (fun i => (y i : Ω)) (w001567 ℂ (ρ ∘ y)) ∧
    ∀ P : v921748 ι, ∃ h : aeval (fun i => (y i : Ω)) P ∈ O, ρ ⟨_, h⟩ = aeval (ρ ∘ y) P
def w188776 : Prop := ∀ (W : W.w689164) (O : W.V) (k : Type) [Field k] [Algebra ℂ k] (ρ : O →+* k) d d' (C : w915899 d) (C' : w915899 d') y y' j j' z z' a a' b (c c' : W.Ω), 2 ≤ d → 2 ≤ d' → w957154.W.v527894 O →
  w392597 ρ → 0 < b → C.J ≤ w001567 ℂ y → C'.J ≤ w001567 ℂ y' → ⇑(W.s ^ b) ∘ y = c • v858917 C.F a y → ⇑(W.s ^ b) ∘ y' = c' • v858917 C'.F a' y' → w452652 ρ y j z → w452652 ρ y' j' z' →
    C.J ≤ w001567 ℂ z ∧ w452174 y y' ≤ w452174 (v858917 C.F a y) (v858917 C'.F a' y') ∧ (∀ n, w452174 y y' ≤ w452174 (v858917 C.F (a * n) z) (v858917 C'.F (a' * n) z')) ∧ ∀ g ∉ w452174 y y', ∃ n, g ∉ w452174 (v858917 C.F (a * n) z) (v858917 C'.F (a' * n) z')
def w991711 : Prop := w806130 → w584338 → w411425 → w188776
def w055707 : Prop := ∀ (W : W.w689164) (O : W.V) (k : Type) [Field k] [Algebra ℂ k] (ρ : O →+* k) d (C : w915899 d) y j z (K : W.F) (n : ℕ), 2 ≤ d → w957154.W.v527894 O → w392597 ρ → w349106 W C y → w452652 ρ y j z →
  w957154.W.w949109 K → w957154.W.v510590 (v343061 y) = K → w957154.W.w806956 O K n → v159054 ℂ (v343061 z) = n ∧ v159054 ℂ (v343061 y) = w957154.W.w627172 K
def w932153 : Prop := W.v824674 → w176785 → v508713 → w239315 → w584338 → w411425 → w188776 → w055707
def w302513 : Prop := ∀ N d (f : w201436 ℂ N d) Y a j M (θ : w201436 ℂ M (d ^ j)) B (H : v178736 θ B) A (Ω k : Type) [Field Ω] [Algebra ℂ Ω] [Field k] [Algebra ℂ k]
  (x : Fin (N + 1) → Ω) (c : Fin (M + 1) → Ω) (x' : Fin (N + 1) → k) (c' : Fin (M + 1) → k), 2 ≤ d → 1 ≤ j → w667230 Y → Std H → w534253 H → x ≠ 0 → c ≠ 0 → x' ≠ 0 → c' ≠ 0 →
  v904517 c = B → v904517 x' = f.v987712^[a] '' Y → w851393 (v343061 x) (v343061 c) → v159054 ℂ (v343061 x') + v159054 ℂ (v343061 c) = v159054 ℂ (v343061 c') + v159054 ℂ (v343061 x) → w581559 A θ (v904517 c') → w452174 x c ≤ w452174 (v858917 f.F j x) (v858917 θ.F 1 c) →
  (∀ n, w452174 x c ≤ w452174 (v858917 f.F (j * n) x') (v858917 θ.F (1 * n) c')) → (∀ g ∉ w452174 x c, ∃ n, g ∉ w452174 (v858917 f.F (j * n) x') (v858917 θ.F (1 * n) c')) → w527364 f Y
def w925339 : Prop := w122920 → w678707 → v508713 → w806130 → w239315 → w584338 → w834191 → w001338 → w050771 → w302513
def w279798 : Prop := ∀ H, W.w681952 H
def w912853 : Prop := w261321 → w390190 → w498812 → w993493 → w915041 → w678707 → w584338 → w834191 → w411425 → w188776 → w055707 → w302513 → w279798

structure w486896 : Prop where
  (w835748 : A.w261321) (w846707 : A.w370465) (ht : A.w527224) (hh : A.v549765) (dom : A.w390190) (w635750 : A.w648548) (w953814 : A.w892165) (w641148 : A.w710439) (w907786 : A.w329354) (w929674 : A.w896220) (fin : A.w383877) (mu : A.w832396) (w520274 : A.w121271) (w136023 : A.w885102) (w305675 : A.w829697)
  (free : A.w021657) (cs : A.w176785) (w237978 : A.w498812) (w454235 : A.w993493) (w105508 : A.w915041) (w169446 : A.w022348) (rk : A.w771037) (pre : A.w384224) (w130284 : A.w825489) (w589918 : A.w832119) (w778044 : A.w122920) (rat : A.w275580)
  (dim : V.w711017) (w979629 : V.w291498) (w695023 : V.w705103) (w022620 : V.w537072) (w770129 : V.w374916) (cone : V.w731612) (w392675 : K.w076074) (chain : K.w111551) (w798643 : K.w218758) (w845128 : K.w961900) (one : K.w018890)
  (w368920 : Z.w252930) (conn : Z.w911734) (w014289 : Z.w451202) (glue : Z.w635875) (jac : Z.w412175) (mod : W.v824674)
structure w965469 : Prop where
  (hk : w370465 → v549765 → w678707) (frob : w370465 → w869592) (pow : w261321 → w896348) (lin : w547508) (w192910 : w134512) (w394080 : w846962) (gp : v508713) (inj : w261321 → w390190 → w256031) (w706403 : w783279) (w248185 : v508713 → w585368)
  (trans : w261321 → w390190 → w896220 → v508713 → Z.w911734 → w437480) (w905348 : w261321 → w370465 → w565434) (w650654 : w261321 → w815444) (copy : w851219) (mat : w693970) (w667821 : Z.w252930 → Z.w911734 → w831040) (ql : v675595) (w609506 : w153551)
  (w117377 : w073563) (w059037 : w175945) (w283667 : w662214) (proj : w240200) (w750231 : w637769) (w602556 : v508713 → w806130) (w511766 : w083478) (w152851 : w261321 → v549765 → w648548 → w892165 → w584338)
  (w132496 : w261321 → w390190 → v508713 → w806130 → w437480 → w584338 → V.w711017 → w834191) (w973498 : w261321 → w390190 → v508713 → w806130 → w437480 → V.w711017 → w001338)
structure w751253 : Prop where
  (w340772 : w309929) (face : w388080) (w197059 : w436059) (w169201 : w492484) (w833144 : w484322) (w746355 : w449606) (w884758 : w886940) (w551451 : w596592) (w534697 : w869446) (inv : w844150) (w759397 : w720195)
  (ld : w669985) (w982310 : w551463) (supp : w159056) (w589131 : w973457) (w223540 : w676427) (w310966 : w767382) (w074524 : w669319) (w742485 : w330461) (w881498 : w907796) (w088807 : w011592) (w560527 : w296812) (w869416 : w742001)
  (w687699 : w823098) (finj : w264045) (w265793 : w490720) (vert : w411499) (w307589 : w455045) (w137494 : w643233) (w375114 : w158587) (w851052 : w592878) (sec : w315837) (cls : w875239) (w700363 : w284462)
  (tor : w880199) (w400192 : w146626) (w563112 : w787766) (res : w411425) (pair : w991711) (w233924 : w932153) (w312765 : w925339) (gamma : w912853)
theorem w581994 (G : w486896) (a : w965469) (b : w751253) : w093517 ∧ w982116 ∧ w050771 ∧ w279798 := by
  have hk := a.hk G.w846707 G.hh
  have w192910 := a.w192910 G.w835748 G.w846707 hk (a.lin G.w835748 G.w846707 hk (a.frob G.w846707) (a.pow G.w835748))
  have gp := a.gp
  have inj := a.inj G.w835748 G.dom
  have w248185 := a.w248185 gp
  have trans := a.trans G.w835748 G.dom G.w929674 gp G.conn
  have w667821 := a.w667821 G.w368920 G.conn
  have w602556 := a.w602556 gp
  have w511766 := a.w511766 gp w602556
  have w152851 := a.w152851 G.w835748 G.hh G.w635750 G.w953814
  have w132496 := a.w132496 G.w835748 G.dom gp w602556 trans w152851 G.dim
  have w340772 := b.w340772 G.cone
  have face := b.face G.w846707 hk G.cone
  have w197059 := b.w197059 G.w305675 G.w169446 G.w770129 w340772
  have w169201 := b.w169201 G.w305675 G.w169446 G.w770129 G.cone w340772
  have w884758 := b.w884758 w340772 (b.w746355 G.w589918 G.w695023 w340772)
  have w551451 := b.w551451 G.cone a.w283667 w340772 face w197059 w884758
  have w534697 := b.w534697 G.w929674 gp w340772 w551451
  have inv := b.inv G.w979629 w340772
  have w759397 := b.w759397 G.w846707 G.hh hk (a.w706403 G.w835748 G.w846707 G.ht G.w635750 G.w953814 hk gp inj) w340772 face w884758
  have ld := b.ld G.w305675 G.w392675 G.chain G.w798643 G.w845128 G.w014289 G.glue a.ql w197059
  have w982310 := b.w982310 G.w907786 G.mu G.one G.w798643 G.w845128
  have supp := b.supp G.w835748 G.w929674 G.w635750 G.w641148 G.w907786 G.w136023 G.jac gp w667821 a.w609506 w340772 w534697 inv ld
  have w589131 := b.w589131 G.w835748 w667821 w340772 inv
  have w223540 := b.w223540 G.w979629 w340772 w589131
  have w742485 := b.w742485 G.w835748 G.w929674 G.w635750 G.w641148 G.w907786 G.fin G.w136023 hk gp w982310 w534697 w759397 (b.w310966 G.w835748 G.dom G.w953814 gp inj w248185 trans w340772 w884758 w223540) (b.w074524 G.w835748 gp w248185 a.w609506 ld w223540)
  have w869416 := b.w869416 hk gp w132496 w884758 w742485 (b.w881498 G.w835748 G.w979629 w248185 w340772 w589131) (b.w088807 G.rat G.dim G.w979629 G.w695023 w340772)
    (b.w560527 G.hh hk G.w022620 G.cone a.proj face w197059 (b.w833144 G.w305675 w340772 w197059) w759397)
  have w687699 := b.w687699 G.w835748 G.dom inj w132496 w340772 w884758
  have finj := b.finj G.w835748 G.w635750 G.w953814 G.fin hk gp face
  have vert := b.vert gp w192910 a.copy a.mat (b.w265793 G.w835748 G.dom G.w846707 G.free hk gp w340772 face finj)
  have w137494 := b.w137494 G.w835748 G.w929674 G.w846707 G.hh hk gp G.cone (a.w905348 G.w835748 G.w846707) w340772 (b.w307589 G.w835748 G.w929674 G.w778044 G.cone trans w132496 w340772 w169201)
  have w851052 := b.w851052 G.w835748 G.w635750 G.w953814 hk gp w982310 w687699 w137494 (b.w375114 G.w835748 G.dom G.w635750 G.w953814 G.w520274 hk gp trans w132496 w340772 face w982310 supp w687699)
  have sec := b.sec G.w835748 G.dom G.w770129 (a.w650654 G.w835748) (a.w059037 a.w117377) w132496 w340772 w169201 w851052
  have w563112 := b.w563112 G.w835748 G.w778044 G.rk G.pre G.dim G.w979629 G.cone hk gp a.w750231 w132496 w340772 (b.cls G.cone w340772) (b.w700363 G.w835748 G.dom G.cone w132496 w340772)
    (b.tor G.w835748 G.w846707 G.hh G.w130284 hk G.cone w132496 face finj) (b.w400192 G.w835748 G.dom hk gp w132496 w340772 face w869416 w687699 vert sec)
  have pair := b.pair w602556 w152851 b.res
  exact ⟨a.w394080 w192910, w551451, w563112, b.gamma G.w835748 G.dom G.w237978 G.w454235 G.w105508 hk w152851 w132496 b.res pair (b.w233924 G.mod G.cs gp w511766 w152851 b.res pair)
    (b.w312765 G.w778044 hk gp w602556 w511766 w152851 w132496 (a.w973498 G.w835748 G.dom gp w602556 trans G.dim) w563112)⟩
end w957154.T
