import P.M11612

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

theorem w306170 {n l m m' : ℕ} {H : w555103 n l} {R R' ι : Type} [CommRing R] [CommRing R'] [Fintype ι] {a : w151962 n m R} {b : w151962 n m' R'}
    {x y g} {d : ι → w927134 A} {u : A →+* B} {δ : w927134 B} {c : ι → B} (k : ∀ f, δ (u f) = ∑ i, u (d i f) * c i)
    (h : ∀ i, w373940 H a b (d i) x y g) : w373940 H a b δ (u.comp x) (u.comp y) (g.map u) := by
  have e : ∀ (m : ℕ) (t : Fin m → A) (s : Fin m → w295602 n A), ad H.L B (∑ j, δ (u (t j)) • fun r => u (s j r)) =
      ∑ i, c i • (ad H.L A (∑ j, d i (t j) • s j)).map u := fun m t s => by
    simp only [← w600122, ← L.w758509, ← L.w963047]
    refine congrArg _ (funext fun r => ?_)
    simp only [k, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
  refine (congrArg₂ (· + _ * ·) (show _ = ∑ i, c i • (g.map (d i)).map u from Matrix.ext fun i j => by
    simp [k, Matrix.sum_apply, mul_comm]) (e _ _ _)).trans (Eq.trans ?_ (congrArg (· * _) (e _ _ _)).symm)
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, ← smul_add, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add _ (map_add u)]
  exact congrArg (fun z : w427199 n A => c i • z.map u) (h i)

variable {D : w063846} {𝒞 : D.v410370} [Fact p.Prime] {e : w579524 D 𝒞 p} {α β : w427199 D.n ℚ} {L L' N : ℕ}
  {a a' c : w873598 e L} {b : w873598 e L'} {κ κ' : w427199 D.n (w119390 p)} {y y' : w295602 D.n ℝ} {U V : w110935 e} {γ : w473129 D.n}
theorem w028418 : v747052 D p 1 := ⟨1, Nat.coprime_one_left p, w150567⟩
theorem w694380 {z} (s : z ∈ U.w380327) : (e.ι.comp z).comp U.j = e.ι := by rw [RingHom.comp_assoc, s, RingHom.comp_id]
theorem w737122 (w : w460388) (w430807 : w703814) {x x' Γ} (h : U.w962158 {z | ∃ α y, w038703 e N α y ∧
    w279396 e N a a' κ α y ((e.ι.comp z).comp x) ((e.ι.comp z).comp x') (Γ.map (e.ι.comp z))}) : w760293 e N a a' κ U.j x x' Γ :=
  fun i f k => (w430807 p _ _ U (w788783 w _)).1 _ h i _ fun z s ⟨α, y, o, t⟩ => w547470 e.toLoc (by
    have := w820787 (e.ι.comp z) U.j x x' Γ f
    rw [w694380 s] at this
    rw [map_pow, map_natCast]
    exact (k α y _ _ _ o t).trans this.symm.dvd)
theorem w341578 (w : w460388) (w410163 : w258687) {x x' Γ} (h : w559729 a b x x' Γ) (k : w590302 p A) (u : U.S →+* A) :
    w559729 a b (u.comp x) (u.comp x') (Γ.map u) := fun φ φ' δ =>
  let ⟨_, d, _, c, _⟩ := w410163 p _ _ U (w788783 w _)
  w306170 (c A u δ k.2.toIsHausdorff) fun i => h φ φ' (d i)
theorem w219439.pull {x π} (h : w219439 a U x) (k : w954675 U V π) : w219439 a V (π.comp x) :=
  ⟨fun i => (congrArg π (h.1 i)).trans (k.2 i), fun z u => h.2 (z.comp π) ((k.w403562 z).trans u)⟩
theorem w417289.pull (w : w460388) (w430807 : w703814) (w410163 : w258687) {x x' Γ π} (F : w417289 a N a' κ U x x' Γ) (k : w954675 U V π) :
    w417289 a N a' κ V (π.comp x) (π.comp x') (Γ.map π) :=
  ⟨⟨F.nb.1.pull k, fun φ l => ((F.nb.2 φ l).map π).imp fun _ u => u.trans (w303627 π).symm⟩,
    ((w430807 p _ _ U (w788783 w _)).2 V π k).1 _ F.w807418, w341578 w w410163 F.fl V.pad π⟩
theorem w676120 {ξ w005195 Γ} (h : w929197 L κ κ') (t : w279396 e N a a' κ α y ξ w005195 Γ) : w279396 e N a a' κ' α y ξ w005195 Γ := ⟨t.1, w917721 t.2.1 h, t.2.2⟩
theorem w417289.v694194 {x x' Γ} (F : w417289 a N a' κ U x x' Γ) (h : w929197 L κ κ') : w417289 a N a' κ' U x x' Γ :=
  ⟨F.nb, F.w807418.mono fun _ _ ⟨α, y, o, t⟩ => ⟨α, y, o, w676120 h t⟩, F.fl⟩
theorem w647257 {ξ w005195 Γ E} (k : ∀ q, w153377 q 1 κ) (t : w279396 e N a a' κ α y' ξ w005195 Γ) (o : a.w662836 ξ y E) :
    ∃ γ ∈ D.w499190 L, w279396 e N a a' κ (α * w430843 γ) y ξ w005195 Γ := by
  obtain ⟨t1, t2, F, F', u, u', w⟩ := t
  obtain ⟨γ, g, rfl, rfl⟩ := ((a.fr _ _ _ o).2.2 _ _).1 u
  refine ⟨γ, g, mul_one (p ^ (2 * N)) ▸ w138600 t1 (w316940 g), ?_, _, F', o, by rwa [w354353, w149260], by
    rw [w728465, w743427, ← Matrix.mul_assoc, ← Matrix.smul_mul, w, Matrix.mul_assoc]⟩
  rw [w439922]
  exact w917721 (w003214 (fun _ => w719297 γ) t2) (by simpa only [mul_one] using w769196 k (w977139 g v387606))
theorem w410531 {ξ w005195 Γ} (l : 3 ∣ L) (k : κ ∈ w784683 D p 3) (t : w279396 e N a a' κ α y ξ w005195 Γ) : w933418.Eqv p 3 α 1 :=
  w557443 three_pos (w917721 (w218201 l t.2.1) (by rw [w410623]; exact k.2.1))
theorem w497020 (h3 : 3 < p) (l : 3 ∣ L) {η g ξ ζ Γ E} (o : Over c a' η g 1) (u : c.w662836 ζ y' E)
    (t : w279396 e N a a' κ α y ξ (ζ.comp η) (g.1.map ζ * Γ)) : w279396 e N a c κ α y ξ ζ Γ := by
  obtain ⟨t1, t2, F, F', v, v', w⟩ := t
  obtain ⟨_, r, -⟩ := w494168 h3 l o u
  obtain ⟨γ, k, s, -⟩ := ((a'.fr _ _ _ r).2.2 _ _).1 v'
  have u' := w815735 k u
  rw [← w221738 y', ← s] at u'
  obtain ⟨_, r, q⟩ := w494168 h3 l o u'
  rw [w221738] at r
  rw [w823089 h3 l r v', w501138, Matrix.mul_one] at q
  rw [q, Matrix.map_mul, Matrix.mul_assoc, Matrix.mul_assoc _ _ F, ← Matrix.mul_smul] at w
  have : Invertible ((g.1.map ζ).map e.w.V.subtype) := ((g.isUnit.map ζ.mapMatrix).map e.w.V.subtype.mapMatrix).invertible
  exact ⟨t1, t2, F, _, v, u', Matrix.mul_right_injective_of_invertible _ w⟩
theorem w829639 (h3 : 3 < p) (l : 3 ∣ L) (k : γ ∈ D.w499190 3) {η g ξ ζ Γ} (o : Over c a' η g (w430843 γ)) (t : w279396 e N a c κ α y ξ ζ Γ) :
    w279396 e N a a' (w342685 p (w430843 γ) * κ) (w430843 γ * α) y ξ (ζ.comp η) (g.1.map ζ * Γ) := by
  obtain ⟨t1, t2, F, F', v, v', w⟩ := t
  obtain ⟨E, r, q⟩ := w494168 h3 l o v'
  exact ⟨one_mul (p ^ (2 * N)) ▸ w138600 (w316940 k) t1, by rw [w439922]; exact w769196 (fun _ => w719297 γ) t2, F, E, v, by rwa [w354353], by
    rw [w728465, ← Matrix.mul_assoc, q, Matrix.map_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← w, Matrix.mul_smul]⟩
theorem w642749 {s ν} (h : s ∈ w931492 e) : w697109 e.w836620 (w237790 p e.H e.μ _) (w237790 p e.H e.μ _) (s * w225860 p e.H e.μ N ν e.W) := by
  rw [w697109, Matrix.map_mul, h.2, w906207]
  obtain ⟨s, rfl⟩ := w300525 h.1
  exact (commute_diagonal _ _).mul_right (commute_diagonal _ _)

def v691239 : Prop := w632955 fun {_ _ p _} e _ => ∀ L, ∀ a ∈ e.𝒜 L, ∀ (A : Type) [CommRing A] φ (x : a.R →+* A) G ψ, w590302 p A → Lift p φ →
  w933418.Lift a ψ → w394300 e a φ x G → IsUnit (w644965 e.H e.μ G) → IsUnit (w644965 e.H e.μ ((e.Φ a ψ).map x))
theorem v229546 (ty : w090124) (w292559 : w183076) : v691239 := w722487 (toE (toP ty)) <| w722487 w292559 <| w220504 fun D C p _ e _ h3 _ w292559 _ ty L a m A _ φ x G ψ pa l l' ⟨χ, k, f⟩ u => by
  obtain ⟨Y, t, rfl⟩ := ((w292559 L a m).2 χ k).2 ψ l' A φ x G pa l f
  have := ((ty _ _ _ ((w292559 L a m).2 ψ l').1 A _ _ _ _ (w581521.w568236.w206300 v387606 (by omega) pa) (w581521.w568236.w411717 l l')).2 Y t).2.1
  refine w324479 pa.2 u (mem_span_singleton.1 (Ideal.Quotient.eq.1 ?_))
  rw [← w303627, ← w303627, Matrix.map_mul, show Y.map (Ideal.Quotient.mk (w584435 p A)) = (1 : w427199 _ A).map (Ideal.Quotient.mk (w584435 p A)) from
    Matrix.ext fun i j => Ideal.Quotient.eq.2 (this i j), Matrix.map_one _ (map_zero _) (map_one _), one_mul]
  rfl
def w437334 : Prop := w632955 fun e _ => w175255 e fun {L} a => ∀ a' ∈ e.𝒜 L, ∀ N κ U x x' Γ, w417289 a N a' κ U x x' Γ → w145145 a a' x x' Γ ∧
  ∀ φ, w933418.Lift a' φ → IsUnit (w644965 e.H e.μ ((e.Φ a' φ).map x'))
theorem w365014 (w : w460388) (w430807 : w703814) (h : v691239) (w292559 : w183076) (fb : w920562) (cn : w943314) (cm : w515952) (w022064 : w767177) : w437334 :=
  w722487 h <| w722487 w292559 <| w722487 (toE (toP fb)) <| w722487 (toE (toP cn)) <| w722487 (toE (toP cm)) <| w722487 w022064 <|
    w220504 fun D C p _ e _ h3 _ ⟨E₀, w022064⟩ _ cm _ cn _ fb _ w292559 _ h M c a m a' m' N κ U x x' Γ F => by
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
  rwa [Matrix.map_mul, mul_nonsing_inv_cancel_right _ _ (w141970 u')] at this
def w643475 : Prop := w632955 fun {D _ p _} e _ => w175255 e fun a => w175255 e fun b => ∀ η g β, v747052 D p β → Over a b η g β → w377851 p η
theorem w695989 (nb : w375998) (sp : w350496) : w643475 := w722487 nb <| w722487 sp <| w220504 fun _ _ _ _ _ _ _ _ sp _ nb M c a m M' c' b m' η g β k o =>
  let ⟨_, ⟨U, x, n, _⟩, _⟩ := nb M c a m
  ((sp M c a m M' c' b m').1 η g β U x k o n).1
theorem w227681 (w : w460388) (w430807 : w703814) (w410163 : w258687) (w910061 : w748115) (w292559 : w183076) (w603763 : w433442) (f1 : w437334) (w022064 : w767177) (hc : w790947) (w368920 : w643475) (up : w989905) : w610366 :=
  w722487 w292559 <| w722487 w603763 <| w722487 f1 <| w722487 w022064 <| w722487 hc <| w722487 w368920 <| w722487 up <|
    w220504 fun D C p _ e _ h3 _ up _ w368920 _ hc _ ⟨E₀, w022064⟩ _ f1 _ w603763 _ w292559 M w335936 a m a' m' N κ U x x' Γ F => by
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
  rwa [← mul_nonsing_inv_cancel_left _ (Γ.map i) (w141970 u), Matrix.map_mul] at t

theorem w412024 {d} (c : d.Coprime p) (h : w940399 D D d β) (k : γ ∈ D.w499190 3) : w038703 e 0 (w430843 γ) (v159054 β D.y₀) :=
  ⟨d, β, w430843 γ * β, 1, 0, c, h, one_mul d ▸ w138600 (w316940 k) h, rfl, ⟨⟨0, w150567⟩, fun a _ => one_mulVec a, ⟨0, 0, by simp⟩,
    fun x i l n u v => by
      rw [L.w611040, zero_mulVec, eq_comm, smul_eq_zero_iff_left n, Int.cast_eq_zero] at u
      rw [w501138, one_mulVec] at v
      rw [u, ← smul_left_injective ℂ n ((one_smul ℂ x).trans v), map_one, zpow_zero]⟩, w150567, zero_mem _,
    fun x _ => by rw [L.w611040, zero_mulVec], by simp⟩
theorem w731930 (w : w460388) (w430807 : w703814) (w357546 : w610366) (on : w018890) : w059462 := w722487 w357546 <| w722487 on <|
    w220504 fun D C p _ e _ h3 _ on _ w357546 M w335936 a m a₁ m₁ a₂ m₂ N κ₁ k₁ κ₂ k₂ U x x₁ x₂ Γ g u F₁ F₂ => by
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
    exact (one_smul _ _).trans this

end w581521.w556393
