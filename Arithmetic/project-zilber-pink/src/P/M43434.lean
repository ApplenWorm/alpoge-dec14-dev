import P.M22643
import P.M86607
import P.M93128
import P.M79009
import P.M94339
import P.M23623
import P.M09274
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w556393
open Matrix w380013 w380013.K w380013.A w380013.w559729 w063846
open Lie (v298013)
open w692049 (w555103)
open w933418 (w940399 v159054 v083616 Over w846758)
open Ideal (mem_span_singleton)
open w581521.w568236 (w126605)
variable {p : ℕ} {A B : Type} [CommRing A] [CommRing B]
variable {D : w063846} {𝒞 : D.v410370} [Fact p.Prime] {e : w579524 D 𝒞 p} {α β : w427199 D.n ℚ} {L L' N : ℕ}
  {a a' c : w873598 e L} {b : w873598 e L'} {κ κ' : w427199 D.n (w119390 p)} {y y' : w295602 D.n ℝ} {U V : w110935 e} {γ : w473129 D.n}
def w915090 : Prop := w786381 (w185926 := (w399838.Y.v836415 5)) (Sₜ := w399838.Y.w632472.top) fun {_ _ p _} e _ => ∀ L, ∀ a ∈ e.𝒜 L, ∀ (A : Type) [CommRing A] φ (x : a.R →+* A) G ψ, w590302 p A → Lift p φ →
  w933418.Lift a ψ → w394300 e a φ x G → IsUnit (w644965 e.H e.μ G) → IsUnit (w644965 e.H e.μ ((e.Φ a ψ).map x))
theorem w898440 (ty : w372996) (w292559 : w181655) : w915090 := w581521.w380013.w786381.up ( w400162 (w575629 (w901604 ty)) <| w400162 w292559 <| w844077 fun D C p _ e _ h3 _ w292559 _ ty L a m A _ φ x G ψ pa l l' ⟨χ, k, f⟩ u => by
  obtain ⟨Y, t, rfl⟩ := ((w292559 L a m).2 χ k).2 ψ l' A φ x G pa l f
  have := ((ty _ _ _ ((w292559 L a m).2 ψ l').1 A _ _ _ _ (w581521.w568236.w206300 v387606 (by omega) pa) (w581521.w568236.w411717 l l')).2 Y t).2.1
  refine w324479 pa.2 u (mem_span_singleton.1 (Ideal.Quotient.eq.1 ?_))
  rw [← w303627, ← w303627, Matrix.map_mul, show Y.map (Ideal.Quotient.mk (w584435 p A)) = (1 : w427199 _ A).map (Ideal.Quotient.mk (w584435 p A)) from
    Matrix.ext fun i j => Ideal.Quotient.eq.2 (this i j), Matrix.map_one _ (map_zero _) (map_one _), one_mul]
  rfl)
def w997148 : Prop := w786381 (w185926 := (w399838.Y.v836415 8)) (Sₜ := w399838.Y.w632472.top) fun e _ => w175255 e fun {L} a => ∀ a' ∈ e.𝒜 L, ∀ N κ U x x' Γ, w417289 a N a' κ U x x' Γ → w145145 a a' x x' Γ ∧
  ∀ φ, w933418.Lift a' φ → IsUnit (w644965 e.H e.μ ((e.Φ a' φ).map x'))
theorem w604012 (w : w460388) (w430807 : w703814) (h : w915090) (w292559 : w181655) (fb : w010274) (cn : w500482) (cm : w367044) (w022064 : w526299) : w997148 := w581521.w380013.w786381.up (
  w400162 h <| w400162 w292559 <| w400162 (w575629 (w901604 fb)) <| w400162 (w575629 (w901604 cn)) <| w400162 (w575629 (w901604 cm)) <| w400162 w022064 <|
    w844077 fun D C p _ e _ h3 _ ⟨E₀, w022064⟩ _ cm _ cn _ fb _ w292559 _ h M c a m a' m' N κ U x x' Γ F => by
  obtain ⟨⟨φ₀, l₀⟩, k₀⟩ := w292559 _ a m
  obtain ⟨⟨φ₁, l₁⟩, k₁⟩ := w292559 _ a' m'
  obtain ⟨-, w857491, -, w811440, -⟩ := w.2 p e.toLoc
  have ok := (k₀ _ l₀).1
  have w594483 := (k₁ _ l₁).1
  obtain ⟨c1, c2⟩ := cn _ _ _ ok e.W rfl e.w836620 U (w788783 w _) w811440
  obtain ⟨I, rfl⟩ := c1 x F.nb.1.1 (F.nb.2 _ l₀)
  obtain ⟨⟨⟨u, -⟩, -⟩, -, w514551, G, g1, g2⟩ := I.fr
  obtain ⟨⟨G', w731638, -⟩, w969539⟩ := fb _ _ _ w594483 U.S I.c.φ x' U.pad I.ok.1.pad.2
  have w807418 : U.w962158 {z | (G' * Γ).map z = (Γ.map I.c.φ * G).map z ∧ w925180 e.H e.μ (G'.map z)} := F.w807418.mono fun z s ⟨α, y, o, t⟩ => by
    obtain ⟨-, x₀, x₁, ε, ε', ν, r, hr, e1, e2, -, w694113, ⟨a1, a2, a3⟩, w747348, w583709, w462446⟩ := w328107 w022064 c m m' o t
    obtain rfl : z.comp I.x = x₀ := RingHom.ext fun f => w671525 _ (DFunLike.congr_fun e1 f)
    obtain rfl : z.comp x' = x₁ := RingHom.ext fun f => w671525 _ (DFunLike.congr_fun e2 f)
    obtain ⟨⟨Z, q, -⟩, -⟩ := fb _ _ _ ok e.W e.w836620 (z.comp I.x) w857491 w811440
    have v := ((c2 0 I).2 _ _ z Z w857491 w811440 q).1 (w466390 a1.1 a2 (w885129 _) (a3 _ ⟨_, l₀, q⟩))
    have v' := w462446 _ ⟨_, l₁, w529939 w731638 v⟩
    have := w051461 (w051461 (a3 _ ⟨_, l₀, w529939 g1 v⟩) (w642749 (N := N) (ν := ν) hr)) (w832757 w747348.1 v')
    rw [← show Γ.map z = _ from Matrix.map_injective (w671525 e.toLoc) w694113] at this
    refine ⟨?_, w466390 w747348.1 w583709 (w885129 _) v'⟩
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_map, ← RingHom.coe_comp, v]
    exact this
  refine ⟨fun B _ φ z G₁ G₂ pb l ⟨_, l1, f1⟩ ⟨_, w079641, f2⟩ => ?_, fun φ l => h _ a' m' _ _ _ G' φ U.pad I.ok.1.pad.2 l ⟨_, l₁, w731638⟩
    (w685102 (w725154 e.tow681938) U.pad.1 (w969539 _ w731638).1 fun i j r => w426179 (w788783 w _) w430807 w807418 fun z _ o => (o.2 i j r).trans (map_zero z).symm)⟩
  obtain ⟨⟨G₀, w586492, -⟩, -⟩ := fb _ _ _ I.ok.1 B φ z pb l
  have u' : IsUnit (I.e⁻¹.map z) := (isUnit_nonsing_inv_iff.2 u).map z.mapMatrix
  have := w051461 (w832757 u' (cm _ _ _ I.ok.1 B _ _ _ _ _ _ _ ok (fun i => w266029 u (w514551 _)) g1 (w832757 u g2) φ z _ _ pb l w586492
    ((k₀ _ l1).2 _ l₀ B φ _ _ pb l f1))) (cm _ _ _ I.ok.1 B _ _ _ _ _ _ _ w594483 (fun i => w126605 (w266029 u (w514551 _)) (F.fl _ _ _)) w731638
      (w051461 (w832757 u g2) (w776011 (w788783 w _) w430807 w807418 fun _ _ o => o.1)) φ z _ _ pb l w586492 ((k₁ _ w079641).2 _ l₁ B φ _ _ pb l f2))
  rwa [Matrix.map_mul, mul_nonsing_inv_cancel_right _ _ (w141970 u')] at this)
def w324003 : Prop := w786381 (w185926 := (w399838.Y.v836415 8)) (Sₜ := w399838.Y.w632472.top) fun {D _ p _} e _ => w175255 e fun a => w175255 e fun b => ∀ η g β, v747052 D p β → Over a b η g β → w377851 p η
theorem w376168 (nb : w976151) (sp : w544598) : w324003 := w581521.w380013.w786381.up ( w400162 nb <| w400162 sp <| w844077 fun _ _ _ _ _ _ _ _ sp _ nb M c a m M' c' b m' η g β k o =>
  let (.intro (b := _) _ ⟨⟨U, x, n, _⟩, _⟩) := nb M c a m
  ((sp M c a m M' c' b m').1 η g β U x k o n).1)
theorem w612378 (w : w460388) (w430807 : w703814) (w410163 : w258687) (w910061 : w748115) (w292559 : w181655) (w603763 : w334143) (f1 : w997148) (w022064 : w526299) (hc : w822996) (w368920 : w324003) (up : w818735) : w153586 := w581521.w380013.w786381.up (
  w400162 w292559 <| w400162 w603763 <| w400162 f1 <| w400162 w022064 <| w400162 hc <| w400162 w368920 <| w400162 up <|
    w844077 fun D C p _ e _ h3 _ up _ w368920 _ hc _ ⟨E₀, w022064⟩ _ f1 _ w603763 _ w292559 M w335936 a m a' m' N κ U x x' Γ F => by
  have P := w737122 w w430807 F.w807418
  have l : 3 ∣ 3 * M := dvd_mul_right _ _
  refine ⟨P, (((w603763 _ N a m a' m' κ _ _ x x' Γ).2 P).2.1 U.pad).2, (f1 M w335936 a m a' m' N κ U x x' Γ F).1, (f1 M w335936 a m a' m' N κ U x x' Γ F).2,
    fun z u => ((hc M w335936 a m a' m' N κ).1 _ _ _).2 fun f h => ?_, fun V π => F.pull w w430807 w410163,
    fun b w841755 c w871141 γ k η g η' g' o o' A _ z ζ w032096 w337609 => ?_⟩
  · rw [← u, ← w820787, w426179 (w788783 w _) w430807 F.w807418 (g := 0) fun v s ⟨α, y, o, t⟩ => w671525 _ ((w820787 (e.ι.comp v) _ _ _ _ f).trans (by
      rw [w694380 s, h α y _ _ _ (w328107 w022064 w335936 m m' o t).1 t, map_zero, map_zero])), map_zero]
  obtain ⟨B, _, i, y, h1, h2, w977972, h4⟩ := w910061 p _ _ U.S η v387606 ⟨c.w589363, c.w619158⟩ (w368920 M w335936 c w871141 M w335936 a' m' η g 1 w028418 o) x' U.pad.1
  obtain ⟨v, ⟨v1, v2⟩, -⟩ := h4 A z ζ w032096 w337609
  have hm : w954675 U (U.up i h1 h2) i := ⟨rfl, fun _ => rfl⟩
  have F' := F.pull w w430807 w410163 hm
  obtain ⟨⟨φ₀, l₀⟩, k₀⟩ := w292559 _ c w871141
  have u : IsUnit (g.1.map y) := g.isUnit.map y.mapMatrix
  refine ⟨U.up i h1 h2, i, y, v, hm, v1, v2, w977972, ?_⟩
  rw [← w977972] at F'
  rw [Units.val_mul, Matrix.map_mul, coe_units_inv, w769529 (w141970 g.isUnit), mul_assoc]
  refine ⟨F'.nb, F'.w807418.mono fun s _ ⟨α, r, q, t⟩ => ⟨w430843 γ * α, r, w118858 k q, ?_⟩, fun φ φ' d => w126605 (w126605 (F'.fl φ (.id _) d)
    (w266029 u (w261987 (k₀ _ l₀).1 o h1 y φ₀ _ d))) (w261987 (k₀ _ l₀).1 o' h1 y φ₀ φ' d)⟩
  obtain ⟨E, n⟩ := t.2.2.elim fun _ t => t.elim fun _ t => up _ a' m' c w871141 η g ((e.ι.comp s).comp y) _ _ o t.2.1
  rw [Matrix.map_mul]
  refine w829639 h3 l k o' (w497020 h3 l o n ?_)
  rwa [← mul_nonsing_inv_cancel_left _ (Γ.map i) (w141970 u), Matrix.map_mul] at t)
theorem w986944 (w : w460388) (w430807 : w703814) (w357546 : w153586) (on : w918227) : w852720 := w581521.w380013.w786381.up ( w400162 w357546 <| w400162 on <|
    w844077 fun D C p _ e _ h3 _ on _ w357546 M w335936 a m a₁ m₁ a₂ m₂ N κ₁ k₁ κ₂ k₂ U x x₁ x₂ Γ g u F₁ F₂ => by
  refine w737122 w w430807 (F₁.w807418.mono fun z s ⟨α, y, o, t⟩ => ?_)
  obtain ⟨α₂, y₂, -, t₂⟩ := (w357546 M w335936 a m a₂ m₂ N κ₂ U x x₂ _ F₂).2.2.2.2.1 _ (w694380 s)
  obtain ⟨d, β, β', τ, h, cd, hb, hb', rfl, w802905, -, -, -, w225275⟩ := o
  obtain ⟨t1, t2, E, E₁, v, v₁, w₁⟩ := id t
  obtain ⟨γ₀, -, t₂⟩ := w647257 (fun _ => w367226 k₂) t₂ v
  obtain ⟨-, s2, E', E₂, v', v₂, w₂⟩ := id t₂
  have l : 3 ∣ 3 * M := dvd_mul_right _ _
  rw [w823089 h3 l v' v, Matrix.map_mul, Matrix.map_mul, Matrix.mul_assoc, ← w₁, Matrix.mul_smul, ← Matrix.mul_assoc] at w₂
  replace w₂ := smul_right_injective _ (pow_ne_zero _ (Nat.cast_ne_zero.2 (by omega))) w₂
  obtain ⟨γ, k, q⟩ := (on N β ⟨d, cd, hb⟩).2 _ _
    ⟨w410531 l k₁ t, M, w335936, a, m, a₁, m₁, U, x, x₁, _, F₁.v694194 (w125699 t2), z, s, w676120 (w125699 t2) t⟩
    ⟨w410531 l k₂ t₂, M, w335936, a, m, a₂, m₂, U, x, x₂, _, F₂.v694194 (w125699 s2), z, s, w676120 (w125699 s2) t₂⟩
    M w335936 a₁ m₁ M w335936 a₂ m₂ _ _ E₁ E₂ _ v₁ v₂ (u.map (e.ι.comp z).mapMatrix) w₂
  rw [q] at s2 v₂ w₂
  rw [w354353, w154042 w802905 w225275] at v₂
  refine ⟨w430843 γ, _, w412024 cd hb' k, w316940 k, ?_, E₁, E₂, w154042 w802905 w225275 ▸ v₁, v₂, ?_⟩
  · have := w003214 (w396064.1 k₁.2.2) (w917721 (w769196 (fun _ => w719297 γ) (w125699 t2)) (w439922 (p := p) (w430843 γ) α ▸ s2))
    rwa [mul_assoc, w282462 h3 k₁.1, mul_one] at this
  · have := congrArg (fun z : w387038 e => z * v083616 α⁻¹) w₂
    simp only [w728465, Matrix.mul_assoc, w233892 t1, Matrix.mul_one] at this
    exact (one_smul _ _).trans this)
end w581521.w556393
