import P.M54515
import P.M86607
import P.M29628
import P.M69771
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w380013.Y
open Matrix K A
open w559729 (w179757 w433939 w835229 w384863 w318516 v165967)
open w990750 hiding w993321
open w933418 (v083616)
theorem w064498 (ty : w372996) (nat : w123242) (w656176 : w186554) (fb : w010274) (w109143 : w476069.w271660) (w644784 : w460388) (red : w450873) : w937169 := fun D 𝒞 g w996693 => by
  obtain ⟨c1, -, E⟩ := w138531 ty nat w656176 fb w109143 w644784 red D 𝒞 g w996693
  obtain ⟨c2, -, w962180⟩ := w039681 ty nat w656176 fb w109143 w644784 red D 𝒞 g w996693
  refine ⟨c1 + c2 + 1, by omega, ?_⟩
  rintro p _ e rfl l M q a w845128 P P' b x h k x' h' k' Y w117922 ⟨F₀, o, w⟩ n ⟨k₁, w456038, w475049, i, c₁, x₁, u₁, -⟩ t a' f' z
  replace E := E p e rfl (by omega)
  replace w962180 := (w962180 p e rfl (by omega)).1
  have h3 := E.v371353
  obtain ⟨-, c, m, j, s, w628036⟩ := e.w369873.w499190 _ a w845128
  have w807418 : ∀ {x y F}, a.w662836 x y F → c.w662836 (x.comp j.toRingHom) y F := fun o => by
    have := w233964 h3 (Dvd.intro _ rfl) w628036 o
    rwa [Units.val_one, v881710, v881710, Matrix.one_mul] at this
  have t' := pull (E.K ⊤) (v014755 w845128) (E.K ⊤) (v014755 m) (η := j.toRingHom) w835229 (fun i => by
    rw [w373940, inv_one, Matrix.one_mul, Matrix.mul_one, show (1 : w427199 _ a.R).map ((v157470 a).d i) = 0 from Matrix.ext fun k l => by
      rw [map_apply, one_apply]; split_ifs <;> simp, zero_add]
    exact congrArg _ (Finset.sum_congr rfl fun j _ => congrArg₂ (a.d i · • ·) (s j).1.symm (funext fun c => ((s j).2 c).symm)))
    E.v592540 (t (.id _)).1 (t _)
  rw [v881710, v881710, inv_one, Matrix.one_mul, Matrix.mul_one] at t'
  have T := E.t t'
  have u : w588642 P c _ (e.C (h * k.map e.W.subtype)) := w373776 m (by rw [← w]; exact w307845) w117922 (w807418 o)
  obtain ⟨U, r, v⟩ := w496615 h3 u (w078764.1 T.v269580) (w292559 e (h' * w364621 e k'))
  have n' : w625294 P U := w041526 r (by
    rw [show w321856 e (Y.map e.ι) = w292559 e (w364621 e Y) from rfl, ← map_mul (w292559 e), Matrix.mul_assoc, ← map_mul (w364621 e)]
    exact (congrArg (fun z => w588642 P c _ (e.C z)) z).mpr u) v T
  have w674330 := w884060 (w193338 w456038)
  have w399631 : IsUnit h'.det := isUnit_of_mul_isUnit_left (det_mul h' k₁ ▸ w884060 i)
  have e1 := (w962180 _ _ (E.trans (w962180 _ _ n).1 n')).2.2.2.2 _ _ _ _ _ _ u₁ v (((isUnit_iff_isUnit_det _).2 (w884060 i)).map (w292559 e)) (by
    rw [← w559729.w769529 (w884060 i)]
    refine (Matrix.map_mul (f := e.K.subtype) (L := (h' * k₁)⁻¹) (M := h' * w364621 e k')) ▸ w384863 ?_ _
    rw [Matrix.mul_inv_rev, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ w399631]
    exact w318516 (v165967 w475049 w674330) (w384863 f' _))
  obtain ⟨y, β, F, e2, w435535, o'⟩ := w506488 v
  have w105579 := q.pow_left 2
  obtain ⟨γ, g1, sp, cg⟩ := w694001 h3 (w178935 h3 (w374367 r e2)) w957932.v419109 w957932.v419109 w435535 w117922 _
    (Nat.pos_of_ne_zero fun z => (v387606 (p := p)).ne_one (by simpa [z] using w105579)) w105579
  obtain ⟨x'', F', o₂, w733626⟩ := w041507 o (w972745 sp)
  have w165681 := w815735 g1 o'
  have w694113 := w971033 (w807418 o₂) w165681 (w237649.v913498 (fun f => w733626 (j f)) (w078764.1 T.v269580))
  obtain rfl : x'' = e.ι.comp x' := RingHom.ext fun f => by simpa using RingHom.congr_fun w694113 (j.symm f)
  refine ⟨⟨v089970 γ y, w342685 p (w430843 γ) * β, _⟩, v475396 e1 (v475396 e2 (w782293 g1 rfl rfl ?_)), w459576 (w558873 h3 (w859955 g1)) w435535,
    w125699 cg, F', o₂, rfl⟩
  rw [w823089 h3 dvd_rfl (w807418 o₂) w165681, Matrix.mul_assoc, Matrix.mul_assoc, ← w002485, w625542 (w316940 g1), Matrix.mul_one]
  rfl
end w581521.w380013.Y
