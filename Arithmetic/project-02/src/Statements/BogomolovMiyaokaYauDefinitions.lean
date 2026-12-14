import Statements.BogomolovMiyaokaYau
import P.M72967
import P.M52319

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1000000

noncomputable section

namespace w164065

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain

theorem w255894 : @BogomolovMiyaokaYau.Arithmetic.SmoothCurve.formsOn = @w439130.w285463.w334086 := rfl
theorem w171286 : @BogomolovMiyaokaYau.Arithmetic.SmoothCurve.constants = @w439130.w285463.v996365 := rfl
theorem w930497 : @BogomolovMiyaokaYau.Arithmetic.SmoothCurve.localRing = @w439130.w285463.w461946 := rfl
theorem w125598 : @BogomolovMiyaokaYau.Arithmetic.SmoothCurve.power = @w439130.w285463.v440608 := rfl
theorem w344184 : @BogomolovMiyaokaYau.Arithmetic.SmoothCurve.pluriformsOn = @w439130.w285463.w108540 := rfl
theorem w750754 : @BogomolovMiyaokaYau.Arithmetic.SmoothCurve.HasValue = @w439130.w285463.w271602 := rfl
theorem w498677 : @BogomolovMiyaokaYau.Arithmetic.SmoothCurve.jacobianWith = @w439130.w285463.w094155 := rfl
theorem w126229 : @BogomolovMiyaokaYau.Arithmetic.SmoothCurve.IsDualising = @w439130.w285463.w251316 := rfl
theorem w114411 : @BogomolovMiyaokaYau.Arithmetic.SmoothCurve.IsNodal = @w439130.w285463.w300133 := rfl
theorem w333682 : @BogomolovMiyaokaYau.Arithmetic.SmoothCurve.PlaneRing = @w439130.w285463.w364763 := rfl
theorem w653864 : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.IsChart = @w439130.w893729.w052580.w449565 := rfl
theorem w094114 : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.wedgeIndex = @w439130.w893729.w052580.w559686 := rfl
theorem w544243 : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.NodeRing = @w439130.w893729.w052580.w907624 := rfl
theorem w753592 : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.IsNode = @w439130.w893729.w052580.v599059 := rfl
theorem w334977 : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.IsThick = @w439130.w893729.w052580.w449344 := rfl
theorem w579373 : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.Node = @w439130.w893729.w052580.v617641 := rfl
theorem w826257 : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.Local = @w439130.w893729.w052580.v349236 := rfl
theorem w478551 : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.rho = @w439130.w893729.w052580.w687699 := rfl
theorem w634935 : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.nodeSum = @w439130.w893729.w052580.w579827 := rfl

variable {F : Type} [Field F]

def up (C : BogomolovMiyaokaYau.Arithmetic.SmoothCurve F) : w439130.w285463 F :=
  @w439130.w285463.mk F _ C.X C.hom C.smooth C.proper C.integral

def down (C : w439130.w285463 F) : BogomolovMiyaokaYau.Arithmetic.SmoothCurve F :=
  @BogomolovMiyaokaYau.Arithmetic.SmoothCurve.mk F _ C.X C.hom C.smooth C.proper C.integral

theorem up_down (C : w439130.w285463 F) : up (down C) = C := rfl
theorem down_up (C : BogomolovMiyaokaYau.Arithmetic.SmoothCurve F) : down (up C) = C := rfl

theorem w265778 {p : BogomolovMiyaokaYau.Arithmetic.SmoothCurve F → Prop} {q : w439130.w285463 F → Prop} (h : ∀ C, p C ↔ q (up C)) :
    (∀ C, p C) ↔ ∀ C, q C :=
  ⟨fun H C => (h (down C)).mp (H (down C)), fun H C => (h C).mpr (H (up C))⟩

theorem w571606 {p : BogomolovMiyaokaYau.Arithmetic.SmoothCurve F → Prop} {q : w439130.w285463 F → Prop} (h : ∀ C, p C ↔ q (up C)) :
    (∃ C, p C) ↔ ∃ C, q C :=
  ⟨fun ⟨C, H⟩ => ⟨_, (h C).mp H⟩, fun ⟨C, H⟩ => ⟨down C, (h _).mpr H⟩⟩

section
variable (C : BogomolovMiyaokaYau.Arithmetic.SmoothCurve F)

theorem w893414 : C.forms = (up C).w382262 := rfl
theorem w881201 : C.genus = (up C).w236986 := rfl
theorem w446912 : C.pluriforms = (up C).w112251 := rfl
theorem w551447 : C.mass = (up C).v296260 := rfl
theorem eq_restrict : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.restrict F _ C = @w439130.w893729.w052580.v243971 F _ (up C) := rfl
theorem w013802 : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.IsGenerator F _ C = @w439130.w893729.w052580.w153433 F _ (up C) := rfl
theorem w848688 : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.integral F _ C = @w439130.w893729.w052580.v950772 F _ (up C) := rfl
theorem w826169 : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.wedgeNorm F _ C = @w439130.w893729.w052580.w496185 F _ (up C) := rfl
theorem w452198 : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.GlobalSections F _ C = @w439130.w893729.w052580.v019152 F _ (up C) := rfl
theorem w163453 {E : Type} [Field E] [Algebra F E] (C' : BogomolovMiyaokaYau.Arithmetic.SmoothCurve E) :
    @BogomolovMiyaokaYau.Arithmetic.SmoothCurve.IsBaseChange F _ C E _ _ C' = @w439130.w285463.v624124 F _ (up C) E _ _ (up C') := rfl

theorem w284558 : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.IsModel F _ C = @w439130.w893729.w052580.w887255 F _ (up C) := by
  funext
  exact propext ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩, fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩⟩

theorem w037027 : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.IsFrame F _ C = @w439130.w893729.w052580.w012146 F _ (up C) := by
  funext
  exact propext ⟨fun h => ⟨h.1, h.2, h.3, h.4⟩, fun h => ⟨h.1, h.2, h.3, h.4⟩⟩

theorem w500882 : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.IsStable F _ C = @w439130.w893729.w052580.v776336 F _ (up C) := by
  funext
  unfold BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.IsStable w439130.w893729.w052580.v776336
  rewrite [w284558 C]
  rfl

variable [NumberField F]

theorem w141655 : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.detDegree F _ _ C = @w439130.w893729.w052580.w885298 F _ _ (up C) := rfl

theorem w149255 : BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.nu C = w439130.w893729.w052580.v885041 (up C) := by
  funext l
  unfold BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.nu w439130.w893729.w052580.v885041
  rewrite [w284558 C]
  rfl

theorem w052415 : BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.tau C = w439130.w893729.w052580.v918804 (up C) := by
  funext l
  unfold BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.tau w439130.w893729.w052580.v918804
  rewrite [w284558 C]
  rfl

end

theorem w346209 (g d : ℕ) (ε A : ℝ) : BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.BoundsWith g d ε A ↔ w439130.w893729.w052580.w117800 g d ε A := by
  unfold BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.BoundsWith w439130.w893729.w052580.w117800 BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.ForCurves w439130.w893729.w052580.w905337
  refine forall₂_congr fun F E => forall₅_congr fun _ _ _ _ _ => w265778 fun C => w265778 fun C' => ?_
  try beta_reduce
  rewrite [w500882 C', w037027 C', w141655 C', w149255 C, w052415 C, w881201 C, w634935]
  exact Iff.rfl

theorem w663885 : BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.ComputableBounds ↔ w439130.w893729.w052580.w749546 := by
  unfold BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.ComputableBounds w439130.w893729.w052580.w749546
  refine exists_congr fun A => and_congr Iff.rfl ?_
  exact forall₄_congr fun g d n ε => imp_congr Iff.rfl (imp_congr Iff.rfl (w346209 g d ε _))

theorem w229029 : BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.SectionIdentities ↔ w439130.w893729.w052580.w489971 := by
  unfold BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.SectionIdentities w439130.w893729.w052580.w489971 BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.ForModels w439130.w893729.w052580.w944772
  refine forall₃_congr fun E _ _ => w265778 fun C => ?_
  try beta_reduce
  rewrite [w284558 C]
  exact Iff.rfl

theorem w921820 : BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.DegreeIdentities ↔ w439130.w893729.w052580.w814609 := by
  unfold BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.DegreeIdentities w439130.w893729.w052580.w814609 BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.ForModels w439130.w893729.w052580.w944772
  refine forall₃_congr fun E _ _ => w265778 fun C => ?_
  try beta_reduce
  rewrite [w284558 C, w037027 C, w141655 C, w826169 C, w848688 C, w551447 C]
  exact Iff.rfl

theorem w899697 : BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.NodeIdentities ↔ w439130.w893729.w052580.w815387 := by
  unfold BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.NodeIdentities w439130.w893729.w052580.w815387
  refine forall₂_congr fun E A => forall₃_congr fun _ _ _ => forall₃_congr fun _ _ _ => w265778 fun C => ?_
  try beta_reduce
  rewrite [w284558 C]
  exact Iff.rfl

theorem w161360 : BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.RankEq ↔ w439130.w893729.w052580.w906366 := by
  unfold BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.RankEq w439130.w893729.w052580.w906366 BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.ForCurves w439130.w893729.w052580.w905337
  refine forall₂_congr fun F E => forall₅_congr fun _ _ _ _ _ => w265778 fun C => w265778 fun C' => ?_
  try beta_reduce
  rewrite [w284558 C', w881201 C]
  exact Iff.rfl

theorem w415319 : BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.FibreIdentities ↔ w439130.w893729.w052580.w207938 := by
  unfold BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.FibreIdentities w439130.w893729.w052580.w207938
  refine forall₂_congr fun E A => forall₃_congr fun _ _ _ => forall₃_congr fun _ _ _ => w265778 fun C => ?_
  try beta_reduce
  rewrite [w284558 C]
  exact Iff.rfl

theorem w519595 : BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.GlobalModel ↔ w439130.w893729.w052580.w397225 := by
  unfold BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.GlobalModel w439130.w893729.w052580.w397225
  refine w571606 fun C => ?_
  try beta_reduce
  rewrite [w500882 C, w881201 C]
  exact Iff.rfl

theorem iff : BogomolovMiyaokaYau.Statement ↔
    w439130.w893729.w052580.w749546 ∧
    w439130.w893729.w052580.w489971 ∧
    w439130.w893729.w052580.w814609 ∧
    w439130.w893729.w052580.w815387 ∧
    w439130.w893729.w052580.w906366 ∧
    w439130.w893729.w052580.w207938 ∧
    w439130.w893729.w052580.w397225 :=
  and_congr w663885 <|
  and_congr w229029 <|
  and_congr w921820 <|
  and_congr w899697 <|
  and_congr w161360 <|
  and_congr w415319 <|
  w519595

end w164065

end
