import P.M33219
import P.M22643
import P.M26789
import P.M72525

set_option autoImplicit false
noncomputable section
namespace w581521.w556393.w960598
open Matrix w380013 w380013.K w380013.w559729 w579530
open Lie (v298013)
open MvPowerSeries (C constantCoeff)
open Ideal.Quotient (mk)

theorem w413949 {p : ℕ} {e : Loc p} {r : w682062 e} {R : Type} [CommRing R] {x : R →+* r.O} : w419489 r.ρ x ↔ ∀ f, ∃ s, (p : r.O) ∣ x f - r.ι s :=
  forall_congr' fun _ => r.res.2.2.2 _
section
variable {D : w063846} {𝒞 : D.v410370} {p : ℕ} [Fact p.Prime] {e : w579524 D 𝒞 p} {L N k : ℕ} {a b : w873598 e L} {κ : w427199 D.n (w119390 p)} {U V T : w110935 e}
  {φ : a.R →+* a.R} {I : w958087 a U φ k} {n : w397618 e}
theorem w887069 {π} (h : w954675 U V π) : (n.map U.j).map π = n.map V.j := congrArg (fun f : _ →+* _ => n.map f) h.1
theorem w929952 (w : w460388) (w430807 : w703814) (w410163 : w258687) {π y g ρ} (s : w681938 N b κ I n V π y g) (h : w954675 V T ρ) :
    w681938 N b κ I n T (ρ.comp π) (ρ.comp y) (g.map ρ) := ⟨s.1, s.2.1, s.2.2.1.comp h, (w179757 (v599770 s.2.2.2.1) ρ).1, by
  have := s.2.2.2.2.pull w w430807 w410163 h
  rwa [Matrix.map_mul, Matrix.map_mul, w887069 h] at this⟩
theorem w706979 {I' : w958087 a T φ k} {τ ω y g} (P : I.w209100 I' τ) (h : w954675 T V ω) :
    w681938 N b κ I n V (ω.comp τ) y g ↔ w681938 N b κ I' n V ω y g := by
  unfold w681938
  rw [P.2.1, P.2.2.1]
  exact and_congr_right' (and_congr_right' (and_congr_left' ⟨fun _ => h, fun _ => P.1.comp h⟩))
end

def w101355 : Prop := w632955 fun {_ _ p _} e _ => ∀ (r : w682062 e.toLoc) N, w725118 e (4 * N + 1) fun {_ _ U _} I => ∀ n ∈ v885827 p e.H e.μ e.w836620 N,
  ∀ b κ V π y g, w681938 N b κ I n V π y g → ∀ (f : U.S →+* w380013.w413510 1 e.W) (F : V.S →+* r.O), f.comp U.j = C → F.comp π = r.ι.comp f →
    w419489 r.ρ (F.comp y) → w353565 π (constantCoeff.comp f) (Set.range y ∪ {u | ∃ i j, u = g i j})
theorem w857491 (w : w460388) (w895915 : w557007) (w292559 : w183076) (w603763 : w433442) (cn : w943314) (w357546 : w610366) (hc : w790947) (ld : w894958) : w101355 :=
  w722487 w292559 <| w722487 (toE (toP w581521.w568236.v795964)) <| w722487 w603763 <| w722487 (toE (toP cn)) <| w722487 w357546 <| w722487 hc <| w722487 (toE ld) <| w722487 (toE (toP v642264)) <|
    w220504 fun D _ p _ e _ _ _ ln _ ld _ hc _ w357546 _ cn _ w603763 _ fb _ w292559 r N M w335936 a m U φ I l _ n hn b κ V π y g ⟨m', _, hm, w109143, F⟩ f Z hf w512847 w530770 => by
  obtain ⟨⟨φ₁, l₁⟩, k₁⟩ := w292559 _ b m'
  have ok := ((w292559 _ a m).2 _ l).1
  have w594483 := (k₁ _ l₁).1
  obtain ⟨I', pl⟩ := ((cn _ _ _ ok e.W rfl e.w836620 U (w788783 w _) (w.2 p _).2.2.2.1).2 _ I).1 V π hm
  obtain ⟨P, w379032, cm, -⟩ := w357546 M w335936 a m b m' N κ V _ _ _ F
  obtain ⟨n1, w570428⟩ := (ln _ (w788783 w _).2.1).2 _ _ n hn
  have := w678882.v202846 r
  have := w678882.w750784 r
  have i := IsFractionRing.injective r.O (FractionRing r.O)
  have := charZero_of_injective_algebraMap i
  have w603763 := w603763 _ N a m b m' κ _ V.j
  obtain ⟨A1, A2, -⟩ := (hc M w335936 a m b m' N κ).2 (FractionRing r.O) _ _ _ _
    (((w603763 _ _ _).1 _ ((algebraMap _ _).comp Z)).1 (((w603763 _ _ _).2 P).2.1 V.pad).1)
  have z : ∀ c, (Z.comp (π.comp I.x)) c ∈ r.ι.range := fun c => ⟨_, (DFunLike.congr_fun w512847 _).symm⟩
  have fl := F.fl
  have w800264 := w517209 (Z := r.ι.range) (β := r.ι.comp f) (g := g.map Z) (k := n.map U.j * I.e) (fun c => ⟨_, rfl⟩) (by
    rw [det_mul, map_mul, RingHom.map_det]
    exact ((w570428 _ ((r.ι.comp f).comp U.j) r.w318654.1.1).mul ((w141970 I.fr.1.1.1).map _).isRegular).ne_zero) fun s t => by
      rw [← w512847, RingHom.coe_comp, ← Matrix.map_map, ← Matrix.map_mul, Matrix.map_mul (f := π), w887069 hm, ← mul_assoc]
      exact w421428 i z (A2 s t)
  rw [← pl.2.2.1] at w379032 cm fl
  rw [← pl.2.1] at cm fl
  obtain ⟨⟨⟨u, -⟩, -⟩, w399631, w514551, G, g1, g2⟩ := I'.fr
  have w384715 := I'.ok.1.pad.2
  obtain ⟨⟨G', w731638, -⟩, -⟩ := fb _ _ _ w594483 V.S I'.c.φ y V.pad w384715
  have q := mul_nonsing_inv_cancel_right _ (g * n.map V.j) (w141970 u)
  exact ld r _ _ _ _ _ U V N I I' π n hn y g G' f Z ok w594483 (w895915 p _ b.R b.t ⟨b.w589363, b.w619158⟩ b.w368920) pl w109143
    (w304167 (w384863 n1 _) (w570428 _ _ V.pad.1) (w304167 w399631 (w141970 u).isRegular w379032)) (fun d => q ▸ w581521.w568236.w126605 (w266029 u (w514551 d)) (fl φ φ₁ d)) w731638
    (q ▸ w051461 (w832757 u g2) (g' := g * n.map V.j * I'.e) (cm V.S _ (.id _) G G' V.pad w384715 ⟨φ, l, g1⟩ ⟨φ₁, l₁, w731638⟩)) hf w512847 w530770
    (fun s => w421428 i z (A1 s)) w800264

def w566471 : Prop := w632955 fun {_ _ p _} e _ => ∀ N k, w725118 e k fun I => ∀ n b κ V π y g, w681938 N b κ I n V π y g → ∀ z ∈ V.w380327,
  ∀ z' : V.S →+* e.W, z.comp π = z'.comp π → (∀ i f, w933418.v209447 b i f → ∀ l, z (y (f l)) = z' (y (f l))) ∧
    ((∀ r, (p : e.W) ∣ z (y r) - z' (y r)) → z.comp y = z'.comp y ∧ g.map z = g.map z')
theorem w504903 (w : w460388) (w910061 : w748115) (w410163 : w258687) (w430807 : w703814) (w603763 : w433442) (w357546 : w610366) (w731930 : w059462) (sp : w973852) : w566471 :=
  w722487 w603763 <| w722487 w357546 <| w722487 w731930 <| w722487 sp <|
    w220504 fun D _ p _ e _ h3 _ sp _ w731930 _ w357546 _ w603763 N k M w335936 a m U φ I _ _ n b κ V π y g s z hz z' e1 => by
  obtain ⟨T, ρ, ρ', h1, h2, h4, x⟩ := w938532 (w788783 w _) w910061 w410163 s.2.2.1 s.2.2.1
  have w857491 := (w788783 w e.toLoc).2.1
  obtain ⟨v, rfl, rfl⟩ := x _ z z' w857491.2 e1.symm
  obtain ⟨-, -, -, ⟨u, -⟩, s1⟩ := w929952 w w430807 w410163 s h1
  obtain ⟨m', k', -, ⟨u', -⟩, s2⟩ := w929952 w w430807 w410163 s h2
  have q := nonsing_inv_mul_cancel_right _ (g.map ρ') (w141970 u)
  rw [h4, ← q, mul_assoc, mul_assoc, ← mul_assoc (g.map ρ)] at s2
  have P := ((w603763 _ 0 b m' b m' _ _ _ _ _ _).2 (w731930 M w335936 a m b m' b m' N κ k' κ k' T _ _ _ _ _
    (u'.mul (isUnit_nonsing_inv_iff.2 u)) s1 s2)).1 _ v
  obtain ⟨w087246, _, c, c', w105579, w358612⟩ := sp M w335936 b m' e.W (v.comp T.j) w857491 _ (w459576 k' (w520097 h3 k'))
  refine ⟨fun i f cf l => ?_, fun d => ?_⟩
  · have o : ∀ z ∈ V.w380327, z (y (f i)) = 1 := fun z hz => by
      obtain ⟨α, _, -, -, -, _, _, -, o, -⟩ := (w357546 M w335936 a m b m' N κ V _ _ _ s.2.2.2.2).2.2.2.2.1 _ (w694380 hz)
      exact w671525 e.toLoc ((Subtype.ext (((cf _ _ _ o).2 i).trans (div_self (cf _ _ _ o).1.2.1))).trans (map_one _).symm)
    exact ((congrArg (_ * ·) (o _ ((h2.w403562 v).trans ((h1.w403562 v).symm.trans hz)))).trans (mul_one _)).symm.trans
      ((w087246 b m' _ _ _ i f i f P cf cf l i).trans ((congrArg (· * _) (o _ hz)).trans (one_mul _)))
  · obtain ⟨r1, r2, -⟩ := w358612 _ _ _ P (w324479 w857491.2 isUnit_one (v874003 w105579 d)) inferInstance
    refine ⟨r1, Eq.trans ?_ (congrArg (Matrix.map · v) q)⟩
    beta_reduce
    rw [Matrix.map_mul, r2, one_mul]
    rfl

def w112108 : Prop := w632955 fun {_ _ p _} e _ => ∀ N, w725118 e (4 * N + 1) fun {_ _ U _} I => U.w806956 → ∀ n ∈ v885827 p e.H e.μ e.w836620 N,
  ∀ b κ V π y g, w681938 N b κ I n V π y g → Nontrivial V.S → (∀ r, ∃ v, (p : V.S) ∣ y r - π v) → ∃ y g, w681938 N b κ I n U (.id _) y g
theorem w807418 (w : w460388) (w410163 : w258687) (w430807 : w703814) (w398810 : w164138) (w510753 : w030628) (ar : w147922) (w292559 : w183076) (hf : v691239) (w857491 : w101355) (w504903 : w566471) : w112108 :=
  w722487 (toE w510753) <| w722487 (toE ar) <| w722487 w292559 <| w722487 hf <| w722487 w857491 <| w722487 w504903 <| w722487 (toE (toP w581521.w568236.v795964)) <| w722487 (toE (toP v642264)) <|
    w220504 fun D _ p _ e _ _ _ ln _ fb _ w504903 _ w857491 _ hf _ w292559 _ ar _ ⟨r⟩ N M w335936 a m U φ I l nb d n hn b κ V π y g s w408590 h => by
  have W := w788783 w e.toLoc
  have hm := s.2.2.1
  have st := (((w430807 p _ _ U W).2 V π hm).2.2.1 d w408590).1
  have inj := w992154 st U.pad V.pad.1
  have key : ∀ u ∈ Set.range y ∪ {u | ∃ i j, u = g i j}, u ∈ π.range := fun u hu => (w398810 p _ _ U W V π u hm d w408590).2 (fun z hz z' e1 => by
    obtain ⟨w087246, w105579⟩ := (w504903 N _ M w335936 a m U φ I l nb n b κ V π y g s z hz z' e1).2 fun r => (h r).elim fun v c => by
      have := dvd_sub (w669836 z c) (w669836 z' c)
      rwa [map_sub, map_sub, show z (π v) = z' (π v) from DFunLike.congr_fun e1 v, sub_sub_sub_cancel_right] at this
    rcases hu with ⟨r, rfl⟩ | ⟨i, j, rfl⟩
    exacts [DFunLike.congr_fun w087246 r, congrFun₂ w105579 i j]) fun z hz => by
      obtain ⟨f, F, f1, rfl, w207706⟩ := ar r _ U V π hm d w408590 z hz
      refine w058720 hu (w857491 r N M w335936 a m U φ I l nb n hn b κ V π y g s f F f1 w207706 (w413949.2 fun c => (h c).elim fun v t => ⟨f v, ?_⟩))
      have := w669836 F t
      rwa [map_sub, show F (π v) = r.ι (f v) from DFunLike.congr_fun w207706 v] at this
  obtain ⟨y, rfl⟩ := w055653 π inj y fun r => key _ (.inl ⟨r, rfl⟩)
  choose g₀ hg using fun i j => key _ (.inr ⟨i, j, rfl⟩)
  obtain rfl : (of g₀).map π = g := Matrix.ext hg
  obtain ⟨m', k', -, w109143, F⟩ := s
  rw [← w887069 hm, ← Matrix.map_mul, ← Matrix.map_mul] at F
  obtain ⟨-, δ, hδ, -⟩ := w410163 p _ _ V W
  obtain ⟨⟨⟨u, -⟩, -⟩, w399631, -, G, g1, g2⟩ := I.fr
  obtain ⟨⟨⟨-, w384715⟩, -⟩, -, t, t1, -, t2⟩ := I.ok
  refine ⟨y, of g₀, m', k', w954675.v011996, w329596 (ln _ U.pad).1 inj w109143, ⟨nb, fun ψ l' => hf _ a m U.S _ I.x G ψ U.pad w384715 l' ⟨φ, l, g1⟩
    (w685102 (w725154 _) U.pad.1 ((fb _ _ _ ((w292559 _ a m).2 _ l).1 U.S _ I.x U.pad w384715).2 G g1).1
      (w466390 u w399631 (t2 ▸ w318516 (w885129 _) (w733844 t1.2)) g2))⟩, w232352 hm st F.w807418, fun φ φ' d => ?_⟩
  obtain ⟨d', hd⟩ := w689368 W w410163 π V.pad.2.toIsHausdorff δ (fun i l => (hm.2 l).symm ▸ (hδ i).2 l) d
  exact w174811 inj hd (F.fl φ φ' d')

theorem w777373 (w : w460388) (w105050 : w300258) (el : w760503) (ex : w870515) (w910061 : w748115) (e1 : w842124) (w410163 : w258687) (w430807 : w703814) (w398810 : w164138) (w510753 : w030628) (ar : w147922)
    (w292559 : w183076) (cn : w943314) (w902116 : w802107) (ch : w492923) (w857491 : w101355) (w504903 : w566471) (w807418 : w112108) : w672629 :=
  w722487 (toE w510753) <| w722487 (toE ar) <| w722487 w292559 <| w722487 (toE (toP cn)) <| w722487 w902116 <| w722487 ch <| w722487 w857491 <| w722487 w504903 <| w722487 w807418 <|
    w220504 fun D _ p _ e _ _ _ w807418 _ w504903 _ w857491 _ ch _ w902116 _ cn _ w292559 _ ar _ ⟨r⟩ N M w335936 a m U φ I l nb n hn P hP w462872 => by
  have W := w788783 w e.toLoc
  obtain ⟨-, pa, -, w811440, -, ac, -⟩ := w.2 p e.toLoc
  have cn := fun U I => ((cn _ _ _ ((w292559 _ a m).2 _ l).1 e.W rfl e.w836620 U W w811440).2 (4 * N + 1) I).1
  have := w678882.v202846 r
  have := W.2.2.1.isPrime
  obtain ⟨𝔪, w944744, le⟩ := P.exists_le_maximal hP.ne_top
  obtain ⟨z, hz, rfl⟩ := (e1 p _ _ U W).2.2.1 𝔪 w944744
  obtain ⟨U₁, τ₁, z, a1, d1, rfl⟩ := v387518 W e1 pa.2 this z
  replace hz : z ∈ U₁.w380327 := (a1.w403562 z).symm.trans hz
  obtain ⟨I₁, P₁⟩ := cn U I U₁ τ₁ a1
  have w612963 : w219439 a U₁ I₁.x := P₁.2.1 ▸ nb.pull a1
  obtain ⟨a', κ, V₀, π₀, x', g', s₀, d₀⟩ := w902116 N M w335936 a m U₁ φ I₁ l w612963 d1 n hn
  obtain ⟨f, F₀, f1, rfl, w207706⟩ := ar r _ U₁ V₀ π₀ s₀.2.2.1 d1 ⟨1, 0, fun t => d₀.one_notMem (t ▸ zero_mem _)⟩ z hz
  obtain ⟨V, F, b, π', y, g, h', s, rfl, w530770⟩ := ch N _ M w335936 a m U₁ φ I₁ l w612963 n a' κ V₀ π₀ x' g' s₀ r.O _ r.ρ F₀ r.w318654.1 r.res.1
    (r.w318654.2.2.1.eq_of_le (RingHom.ker_ne_top _) ((Ideal.span_singleton_le_iff_mem _).2 r.res.2.1)).symm
    (w413949.2 fun c => ⟨_, 0, (sub_eq_zero.2 (DFunLike.congr_fun w207706 _)).trans (mul_zero _).symm⟩)
  obtain ⟨i, c, cf, -⟩ := e.w369873.fn _ b s.1
  obtain ⟨h, h1, h2⟩ := e.w369873.eta _ b s.1 i c cf
  obtain ⟨h', h4⟩ := Ideal.Quotient.mk_surjective h⁻¹.1
  obtain ⟨U₂, V₂, τ, ρ, ω, f', w747348, w583709, w462446, d2, w570428, w810668, rfl, w623347⟩ := w511153 W el ex w910061 e1 w410163 w430807 s.2.2.1 d1 y (fun o : Option _ => o.elim h' c) h2
    (Subring.closure_mono (Set.insert_subset ⟨none, h4⟩ fun _ ⟨j, t⟩ => ⟨some j, t⟩)) r.w318654.2.2.2 (w105050 p 1 _ _ W.1 pa w811440).2.2.1.2 r.w318654.1.2
    (w124419 r.w318654.2.2.2 r.w318654.2.2.1.isPrime) (F := F) w207706 (w413949.1 w530770) fun o => ((w398810 p _ _ U₁ W V _ _ s.2.2.1 d1 F.domain_nontrivial).1
      (fun z hz z' e1 => by
        have E := (w504903 N _ M w335936 a m U₁ φ I₁ l w612963 n b κ V _ y g s z hz z' e1).1 i c cf
        refine w875217.1 (o.rec ?_ fun j => congrArg _ (E j))
        show w693447 (z.comp y) (mk _ h') = w693447 (z'.comp y) (mk _ h')
        rw [h4]
        exact congrArg (·⁻¹.1) (Units.ext (RingHom.eqOn_set_closure (f := w693447 (z.comp y)) (g := w693447 (z'.comp y))
          (by rintro _ ⟨j, rfl⟩; exact congrArg (mk _) (E j)) h1) : Units.map (w693447 _).toMonoidHom h = Units.map (w693447 _).toMonoidHom h))
      _ hz (w058720 (.inl ⟨_, rfl⟩) (w857491 r N M w335936 a m U₁ φ I₁ l w612963 n hn b κ V _ y g s f F f1 w207706 w530770))).imp fun _ =>
        .imp fun _ => .imp_left MvPowerSeries.isUnit_iff_constantCoeff.2
  obtain ⟨I₂, P₂⟩ := cn U₁ I₁ U₂ τ w747348
  obtain ⟨y₀, g₀, s₂⟩ := w807418 N M w335936 a m U₂ φ I₂ l (P₂.2.1 ▸ w612963.pull w747348) d2 n hn b κ V₂ ω _ _
    ((w706979 P₂ w462446).1 (w810668 ▸ w929952 w w430807 w410163 s w583709)) w570428 w623347
  obtain ⟨Q, -, q⟩ := ((w430807 p _ _ U W).2 U₂ _ (a1.comp w747348)).2.2.2 P ((w584435 p e.W).comap (constantCoeff.comp f')) hP inferInstance w462872 le
  exact ⟨b, κ, U₂, _, _, _, (w706979 P₁ w747348).2 ((w706979 P₂ w954675.v011996).2 s₂), Q, q⟩
theorem v675756 (w : w460388) (w105050 : w300258) (w895915 : w557007) (el : w760503) (ex : w870515) (w910061 : w748115) (e1 : w842124) (w410163 : w258687) (w430807 : w703814) (w398810 : w164138) (w510753 : w030628)
    (ar : w147922) (w292559 : w183076) (w603763 : w433442) (hf : v691239) (cn : w943314) (ld : w894958) (hc : w790947) (w357546 : w610366) (w902116 : w802107) (w731930 : w059462) (sp : w973852)
    (ch : w492923) : w672629 :=
  have a := w857491 w w895915 w292559 w603763 cn w357546 hc ld
  have b := w504903 w w910061 w410163 w430807 w603763 w357546 w731930 sp
  w777373 w w105050 el ex w910061 e1 w410163 w430807 w398810 w510753 ar w292559 cn w902116 ch a b (w807418 w w410163 w430807 w398810 w510753 ar w292559 hf a b)

end w581521.w556393.w960598
