import P.M70321
import P.M35747
import P.M54638

set_option autoImplicit false
noncomputable section
namespace w581521.w167885.w358809
open Matrix NumberField w581521.w933418 w128585 w864864
open Subring (inclusion closure)
variable {D : w063846} {C : D.v410370} {s : v088177} {K : w559729} {W : w128585 D C s K} {y : w295602 D.n ℝ} {S S' T : Subring W.F} {O O' : Subring ℂ}
  {L M M' d l N p : ℕ} {i : Fin (C.r 3)} {j j' : Fin W.n} {H : w692049.w555103 s.N l} {ι B : Type} [CommRing B]

theorem w419333 {n : ℕ} {a b c : w427199 n ℚ} : Eqv p M a b → Eqv p M b c → Eqv p M a c := fun ⟨k, X, e⟩ ⟨k', Y, e'⟩ =>
  ⟨k + k', (p : ℤ) ^ k' • X + (p : ℤ) ^ k • Y, Matrix.ext fun i j => by
    have u := congrFun₂ e i j
    have w := congrFun₂ e' i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, map_apply, smul_eq_mul] at u w ⊢
    push_cast
    linear_combination (p : ℚ) ^ k' * u + (p : ℚ) ^ k * w⟩
theorem w322766 (r : ℚ) : (r : W.F) ∈ w220534 W.F ⊤ := ⟨r, trivial, map_ratCast _ r⟩
theorem w009868 (h : ∀ r : ℚ, (r : W.F) ∈ T) : w220534 W.F ⊤ ≤ W.w473227 T := w647731 fun c _ =>
  (Algebra.IsIntegral.isIntegral (R := ℚ) c).map_of_comp_eq ((Rat.castHom W.F).codRestrict T h) _ (Subsingleton.elim _ _)
theorem w688745 (o : W.v522024 O L i T) (q : ∀ r : ℚ, (r : W.F) ∈ T) (f : ∀ l, W.f i l ∈ T) {F : Type} [Field F] [IsAlgClosed F] (ε : T →+* F)
    (k : Subfield F) (c : ∀ x, IsIntegral k x → x ∈ k) (m : ∀ l, ε ⟨_, f l⟩ ∈ k) (a : T) : ε a ∈ k := by
  obtain ⟨χ, e⟩ := w556393.w101995.ext (inclusion (w708049 (S := T))) (fun b => let ⟨P, u, z⟩ := b.2
    ⟨P, u, Subtype.ext ((Polynomial.hom_eval₂ P _ (W.w473227 T).subtype b).trans z)⟩) ε fun b u => by
      rw [show b = 0 from Subtype.ext (congrArg Subtype.val u :), map_zero]
  obtain ⟨h, hm, -, h0, hi, ha⟩ := w901990 o
  have z : W.Z ⊤ i ≤ W.w473227 T := w319990 (w009868 q) fun l => w708049 (f l)
  have t : ∀ b : W.w473227 T, b.1 ∈ W.w473227 (W.Z ⊤ i) → χ b ∈ k := fun b u => c _ (w146599 z χ k.toSubring (fun r => by
    obtain ⟨x, w, v⟩ := w319990 (S := (k.toSubring.comap χ).map (W.w473227 T).subtype) (fun x w => ⟨⟨x, w009868 q w⟩, c _ (w146599
      (S := (Rat.castHom W.F).range) (fun _ ⟨r, v⟩ => v ▸ w708049 (q r)) χ k.toSubring (by
        rintro ⟨_, r, rfl⟩
        exact (eq_ratCast (χ.comp ((Rat.castHom W.F).codRestrict _ fun r => w708049 (q r))) r).symm ▸ SubfieldClass.ratCast_mem k r)
      (w009868 (T := (Rat.castHom W.F).range) (fun r => ⟨r, rfl⟩) w)), rfl⟩) (fun l => ⟨inclusion w708049 ⟨_, f l⟩, Subring.mem_comap.2 (e _ ▸ m l), rfl⟩) r.2
    exact (Subtype.ext v : x = inclusion z r) ▸ Subring.mem_comap.1 w) u)
  obtain ⟨n, u⟩ := ha a.2
  have w := t (⟨h, w277693 z hm⟩ ^ n * inclusion w708049 a) u
  have v : χ ⟨h, w277693 z hm⟩ ≠ 0 := ((IsUnit.of_mul_eq_one ⟨_, w277693 (sup_le w708049 (w009868 q)) hi⟩
    (Subtype.ext (mul_inv_cancel₀ h0))).map χ).ne_zero
  rw [map_mul, map_pow, e] at w
  exact inv_mul_cancel_left₀ (pow_ne_zero n v) (ε a) ▸ mul_mem (inv_mem (pow_mem (t _ hm) n)) w
def w385141 (r : W.S j ≤ S) (e : Fin s.m → w927134 S) : Prop :=
  ∀ (R : Type) [CommRing R] (φ : S →+* R) (δ : w927134 R) a, δ (φ a) = ∑ l, δ (φ (inclusion r ((W.P j).t l))) * φ (e l a)
theorem w385141.eq {r : W.S j ≤ S} {e} (h : w385141 r e) {φ : S →+* B} {δ : w927134 B} {l}
    (k : ∀ b, δ (φ (inclusion r ((W.P j).t b))) = if l = b then 1 else 0) (a) : δ (φ a) = φ (e l a) := by simp [h B φ δ a, k]

variable (j j') (α : ι → w427199 D.n ℚ) (ω : w340002)
structure w654880 (pr : ι → B →+* W.F) (μ : S →+* B) (μ' : S' →+* B) (ρ : ℚ →+* B) (c : w427199 s.N B) (c' w : B) (δ : Fin s.m → w927134 B) : Prop where
  inj : ∀ b, (∀ i, pr i b = 0) → b = 0
  m : ∀ i, (pr i).comp μ = S.subtype
  m' : ∀ i, (pr i).comp μ' = (W.π (α i) : W.F →+* W.F).comp S'.subtype
  w871141 : ∀ i, c.map (pr i) = W.c j j' (α i)
  w383109 : ∀ i, pr i w = algebraMap _ _ ω
  w457948 : ∀ i l b, pr i (δ l b) = W.d j l (pr i b)
  un : c' * c.det = 1
def w892023 (μ : S →+* B) (μ' : S' →+* B) (ρ : ℚ →+* B) (c : w427199 s.N B) (c' w : B) : Prop :=
  ∀ T : Subring B, (∀ a, μ a ∈ T) → (∀ a, μ' a ∈ T) → (∀ a, ρ a ∈ T) → (∀ a b, c a b ∈ T) → c' ∈ T → w ∈ T → ∀ b, b ∈ T
variable {j j' α ω} {pr : ι → B →+* W.F} {μ : S →+* B} {μ' : S' →+* B} {ρ : ℚ →+* B} {c : w427199 s.N B} {c' w : B} {δ : Fin s.m → w927134 B}
  (A : W.w706838 H N)
section
variable (z : w654880 j j' α ω pr μ μ' ρ c c' w δ) (i : ι)
include z
theorem w654880.v121055 : S ≤ (pr i).range ∧ W.pS (α i) S' ≤ (pr i).range ∧ ∀ r : ℚ, (r : W.F) ∈ (pr i).range :=
  ⟨fun a m => ⟨_, RingHom.congr_fun (z.m i) ⟨a, m⟩⟩, fun _ ⟨a, m, e⟩ => ⟨_, (RingHom.congr_fun (z.m' i) ⟨a, m⟩).trans e⟩,
    fun r => ⟨_, eq_ratCast ((pr i).comp ρ) r⟩⟩
theorem w654880.le (g : w892023 μ μ' ρ c c' w) (h : S ≤ T) (h' : W.pS (α i) S' ≤ T) (k : w220534 W.F ⊤ ≤ T) (u : ∀ a b, W.c j j' (α i) a b ∈ T)
    (u' : (W.c j j' (α i)).det⁻¹ ∈ T) : (pr i).range ≤ T := by
  rintro _ ⟨b, rfl⟩
  have e : pr i c' = (W.c j j' (α i)).det⁻¹ := eq_inv_of_mul_eq_one_left (by
    rw [← z.w871141, ← RingHom.mapMatrix_apply, ← RingHom.map_det, ← map_mul, z.un, map_one])
  refine g (T.comap (pr i)) (fun a => ?_) (fun a => ?_) (fun r => ?_) (fun a b => ?_) ?_ ?_ b <;> rw [Subring.mem_comap]
  exacts [(show pr i (μ a) = a from RingHom.congr_fun (z.m i) a) ▸ h a.2, h' ⟨a, a.2, (RingHom.congr_fun (z.m' i) a).symm⟩,
    k ⟨r, trivial, (map_ratCast _ r).trans (eq_ratCast ((pr i).comp ρ) r).symm⟩, (show pr i (c a b) = _ from congrFun₂ (z.w871141 i) a b) ▸ u a b, e ▸ u',
    k ⟨ω, trivial, (z.w383109 i).symm⟩]
include A
variable (r : W.S j ≤ S) (r' : W.S j' ≤ S')
omit i in
theorem w654880.v207258 (k : ∀ i, w940399 D D d (α i)) : (W.P j).v838904 (μ.comp (inclusion r)) (W.P j') (μ'.comp (inclusion r')) δ c :=
  w972672 z.inj z.w457948 ((isUnit_iff_isUnit_det c).2 (.of_mul_eq_one_right _ z.un)) fun i => by
    rw [← RingHom.comp_assoc, ← RingHom.comp_assoc, z.m, z.m', z.w871141]; exact (A.hk j j' d _ (k i)).1
include r r'
theorem w654880.v847465 (reg : w672629) (g : w892023 μ μ' ρ c c' w) (k : w940399 D D d (α i)) (o : W.v522024 O L (W.i j) S) (o' : W.v522024 O L (W.i j') S') :
    (pr i).range ≤ W.w473227 (S ⊔ W.pS (α i) S' ⊔ w220534 W.F ⊤) ∧ W.v522024 ⊤ (L * d ^ 2) (W.i j) (pr i).range := by
  obtain ⟨h, q⟩ := (reg D C s K W _ H N A j j').2.2 d _ k
  have e := inf_le_inf (w086218 (W := W) (mul_dvd_mul_right o.1.2 (d ^ 2))) (w768119 (sup_le_sup_right
    (sup_le_sup r (show W.pS (α i) _ ≤ W.pS (α i) _ from fun _ ⟨a, m, e⟩ => ⟨a, r' m, e⟩)) (w220534 W.F ⊤)))
  have t := le_inf_iff.1 (z.le i g (le_inf (o.2.1.trans (w086218 (dvd_mul_right _ _))) ((le_sup_left.trans le_sup_left).trans w708049))
    (le_inf (fun _ ⟨a, m, e⟩ => e ▸ A.w470172 k (o'.2.1 m)) ((le_sup_right.trans le_sup_left).trans w708049))
    (le_inf w768671 (le_sup_right.trans w708049)) (fun a b => e ((q ⊤ h).1 a b).2) (by
      rw [← Ring.inverse_eq_inv, ← det_nonsing_inv]; exact w835024 fun a b => e ((q ⊤ h).1 a b).1))
  exact ⟨t.2, w927693 A k o o' (A.w096560 j) (A.w096560 j') (fun l => r' (A.w618466 l)) ⟨mul_pos o.1.1 (pow_pos k.1 2), o.1.2.mul_right _⟩
    (dvd_mul_right _ _) dvd_rfl (z.v121055 i).1 (z.v121055 i).2.1 t.1 t.2⟩
theorem w654880.ev (g : w892023 μ μ' ρ c c' w) (k : w940399 D D d (α i)) {ε ε'} (h : W.w300491 y ε) (h' : W.w300491 (v159054 (α i) y) ε') : ∃ x : B →+* ℂ,
    ε = x.comp μ ∧ ε' = x.comp μ' ∧ x w = ω ∧ W.E j' (v159054 (α i) y) * v083616 (α i) = c.map x * W.E j y := by
  have m := h.v509008
  obtain ⟨c₀, e, q⟩ := (A.hk j j' d _ k).2 y m (r.trans h.le) (r'.trans h'.le)
  obtain ⟨⟨G, u⟩, t, -⟩ := A.fr j' _ _ (h'.v163401 r')
  obtain ⟨X, t⟩ := w686974 (t G u).1.1
  have n : c₀.det ≠ 0 := fun n => by
    have : G * c₀ * (W.E j y * v083616 (α i)⁻¹ * X) = 1 := by
      rw [← t, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc G, ← q, Matrix.mul_assoc G, Matrix.mul_assoc _ (v083616 _), ← w728465,
        w518282 k, w501138, Matrix.mul_one]
    simpa [n] using congrArg det this
  let w809109 : w427199 s.N (W.L y) := of fun a b => ⟨_, (e a b).v509008⟩
  have v := (A.loc y m).2 w809109.det (by rw [RingHom.map_det, show (W.ev y).mapMatrix w809109 = c₀ from Matrix.ext fun a b => (e a b).2.2]; exact n)
  rw [show w809109.det.1 = (W.c j j' (α i)).det from (W.L y).subtype.map_det w809109] at v
  obtain ⟨x, P⟩ : ∃ x : (pr i).range →+* ℂ, W.w300491 y x := Exists.intro _ <| w809121 m (z.le i g h.le (fun _ ⟨a, b, e⟩ => e ▸ ((A.pull d _ k y m _ _).2 (h' ⟨a, b⟩)).v509008) (w647731 fun c _ => (A.w688498 m c).v509008)
    (fun a b => (e a b).v509008) v)
  have P : ∀ b a, pr i b = a → W.w820043 y a _ := fun b a e => (congrArg (W.w820043 y · _) e).mp (P ((pr i).rangeRestrict b))
  exact ⟨x.comp (pr i).rangeRestrict, RingHom.ext fun a => (h a).v584265 (P _ _ (RingHom.congr_fun (z.m i) a)),
    RingHom.ext fun a => (h' a).v584265 ((A.pull d _ k y m _ _).1 (P _ _ (RingHom.congr_fun (z.m' i) a))), (P _ _ (z.w383109 i)).v584265 (A.w688498 m ω),
    q.trans (congrArg (· * _) (Matrix.ext fun a b => (e a b).v584265 (P _ _ (congrFun₂ (z.w871141 i) a b))))⟩
end
include A
theorem w269440 (w107538 : w951829) (w278648 : w877933) {r : W.S j ≤ S} (e : (inclusion r).Etale) : ∃ e, w385141 r e ∧ ∀ l (a : S), W.d j l a = e l a := by
  obtain ⟨⟨e, h⟩, k⟩ := w107538 _ _ _ ((((w278648 _ _ _ (A.w368920 j).1).2.2.2.1 S (inclusion r)).1).2 e)
  have t : w385141 r e := fun R _ φ δ => (k e h).2 R φ _ (w630479 φ δ)
  exact ⟨e, t, fun l => t.eq (φ := S.subtype) fun b => ((A.w368920 j).2.2.2.1 l _).symm.trans (by
    rw [((A.w368920 j).2.1.dt l b).1]; split_ifs <;> rfl)⟩
theorem w007793 (k : ∀ i, w940399 D D d (α i)) (r : W.S j ≤ S) (r' : W.S j' ≤ S') (h : ∀ l, ∀ a : S, W.d j l a ∈ S) {e} (h' : w385141 r' e) {n : ℕ}
    (n0 : n ≠ 0) (o : ω ^ n = 1) : ∃ (B : Type) (_ : CommRing B) (pr : ι → B →+* W.F) (μ : S →+* B) (μ' : S' →+* B), ∃ ρ c c' w δ,
      w654880 j j' α ω pr μ μ' ρ c c' w δ ∧ w892023 μ μ' ρ c c' w := by
  choose δ hδ using fun l => w882982 (W.d j l) ι
  let μ : S →+* ι → W.F := RingHom.pi fun _ => S.subtype
  let μ' : S' →+* ι → W.F := RingHom.pi fun i => (W.π (α i) : W.F →+* W.F).comp S'.subtype
  let ρ : ℚ →+* ι → W.F := RingHom.pi fun _ => Rat.castHom _
  let c : w427199 s.N (ι → W.F) := of fun a b i => W.c j j' (α i) a b
  let c' : ι → W.F := fun i => (W.c j j' (α i)).det⁻¹
  let w : ι → W.F := fun _ => algebraMap _ _ ω
  have z : w654880 j j' α ω (Pi.evalRingHom _) μ μ' ρ c c' w δ := ⟨fun _ => funext, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun i l b => hδ l b i, funext fun i => (congrArg (c' i * ·) ((Pi.evalRingHom (fun _ => W.F) i).map_det c)).trans
      (inv_mul_cancel₀ ((isUnit_iff_isUnit_det _).1 (A.hk j j' d _ (k i)).1.lie.1).ne_zero)⟩
  let 𝒯 : Set (Subring (ι → W.F)) := {T | (∀ a, μ a ∈ T) ∧ (∀ a, μ' a ∈ T) ∧ (∀ a, ρ a ∈ T) ∧ (∀ a b, c a b ∈ T) ∧ c' ∈ T ∧ w ∈ T}
  have t : sInf 𝒯 ∈ 𝒯 := ⟨fun a => Subring.mem_sInf.2 fun _ u => u.1 a, fun a => Subring.mem_sInf.2 fun _ u => u.2.1 a,
    fun a => Subring.mem_sInf.2 fun _ u => u.2.2.1 a, fun a b => Subring.mem_sInf.2 fun _ u => u.2.2.2.1 a b,
    Subring.mem_sInf.2 fun _ u => u.2.2.2.2.1, Subring.mem_sInf.2 fun _ u => u.2.2.2.2.2⟩
  obtain ⟨t1, t2, w823203, w748634, w874698, w673434⟩ := t
  have st : ∀ l, v853596 (δ l) (sInf 𝒯) ∈ 𝒯 := fun l => by
    obtain ⟨u, v⟩ := w721434 (A.w368920 j).2.1 (A.w368920 j).2.2.1.1 (z.v207258 A r r' k) (fun _ => t1 _) (fun _ => t2 _) w748634 l
    have x : ∀ a, (∀ i, W.d j l (a i) = 0) → δ l a ∈ sInf 𝒯 := fun a q => (funext fun i => (hδ l a i).trans (q i) : δ l a = 0) ▸ zero_mem _
    refine ⟨fun a => ⟨t1 a, (funext (hδ l _) : δ l (μ a) = μ ⟨_, h l a⟩) ▸ t1 _⟩, fun a => ⟨t2 a, ?_⟩, fun a => ⟨w823203 a, x _ fun i => ?_⟩,
      fun a b => ⟨w748634 a b, v a b⟩, w204473 (w835024 fun a b => ⟨w748634 a b, v a b⟩) w874698 z.un, w673434, x _ fun _ => w771749 _ n0 ?_⟩
    · rw [h' _ μ']; exact sum_mem fun b _ => mul_mem (u b) (t2 _)
    · exact (congrArg _ (Rat.cast_def a)).trans (by simp [Derivation.leibniz_div])
    · exact (map_pow _ ω n).symm.trans (o ▸ map_one _)
  choose δ' q using fun l => w079127 (δ l) _ fun a m => (sInf_le (st l) m).2
  refine ⟨(sInf 𝒯 :), _, fun i => (Pi.evalRingHom _ i).comp (sInf 𝒯).subtype, μ.codRestrict _ t1, μ'.codRestrict _ t2, ρ.codRestrict _ w823203,
    of fun a b => ⟨_, w748634 a b⟩, ⟨_, w874698⟩, ⟨_, w673434⟩, δ', ⟨fun _ u => Subtype.ext (funext u), fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
      fun i l b => (congrFun (q l b) i).trans (hδ l b i), Subtype.ext ((congrArg (c' * ·) ((sInf 𝒯).subtype.map_det _)).trans z.un)⟩,
    fun T a1 a2 a3 w560602 w531508 w142267 b => ?_⟩
  obtain ⟨b', u, v⟩ := sInf_le (show T.map (sInf 𝒯).subtype ∈ 𝒯 from ⟨fun a => ⟨_, a1 a, rfl⟩, fun a => ⟨_, a2 a, rfl⟩, fun a => ⟨_, a3 a, rfl⟩,
    fun a b => ⟨_, w560602 a b, rfl⟩, ⟨_, w531508, rfl⟩, _, w142267, rfl⟩) b.2
  exact (Subtype.ext v : b' = b) ▸ u
variable [Fact p.Prime] {v : v921748 p} (P : W.w022746 N v)
include P
theorem w654880.v037707 (z : w654880 j j' α ω pr μ μ' ρ c c' w δ) (pt : v441779) (w754151 : w397094) (w043961 : w749992) (r : W.v031281 v.V L j S) (r' : W.v031281 v.V L j' S')
    (cp : L.Coprime p) {e o α₀} {i : ι} (k : α i ∈ w263970 v D L e o α₀) (op : W.v522024 ⊤ M (W.i j) (pr i).range) (ε : (pr i).range →+* ℂ) {x}
    (hx : ε.comp (pr i).rangeRestrict = x) (h : ∀ (a : S) (b : w340002), a.1 = algebraMap _ _ b → x (μ a) = b)
    (h' : ∀ (a : S') (b : w340002), a.1 = algebraMap _ _ b → x (μ' a) = b) : ∃ β ∈ w263970 v D L e o α₀, ∃ y, W.w300491 y (x.comp μ) ∧
      W.w300491 (v159054 β y) (x.comp μ') ∧ W.E j' (v159054 β y) * v083616 β = c.map x * W.E j y := by
  obtain ⟨σ, y, t⟩ := (pt D C s K W _ H N A j).1 ⊤ M _ ε (r.le.trans (z.v121055 i).1) op
  have m := t.v509008
  have m' := w711136 k.1 m
  have t : ∀ b a, pr i b = a → W.w820043 y a (σ.symm (x b)) := fun b a e => e ▸ hx ▸ t ((pr i).rangeRestrict b)
  have u : ∀ a : S, W.w820043 y a (σ.symm (x (μ a))) := fun a => t _ _ (RingHom.congr_fun (z.m i) a)
  have u' : ∀ a : S', W.w820043 (v159054 (α i) y) a (σ.symm (x (μ' a))) := fun a => (A.pull _ _ k.1 y m _ _).1 (t _ _ (RingHom.congr_fun (z.m' i) a))
  have f : W.v869863 S σ := fun b q => (σ.symm_apply_eq.1 ((u ⟨_, q⟩).v584265 (A.w688498 m b))).symm.trans (h _ b rfl)
  have f' : W.v869863 S' σ := fun b q => (σ.symm_apply_eq.1 ((u' ⟨_, q⟩).v584265 (A.w688498 m' b))).symm.trans (h' _ b rfl)
  obtain ⟨_, _, _, k₀, c₀⟩ := (r.w609940 σ).1 f
  obtain ⟨y', a, k₁, c₁⟩ := w178232 k₀ r.w955998.1.1 r.w955998.1.2 m
  obtain ⟨_, a', k₂, c₂⟩ := w178232 k₀ r.w955998.1.1 r.w955998.1.2 m'
  replace c₁ := w917721 c₁ c₀
  replace c₂ := w917721 c₂ c₀
  obtain ⟨v1, v2, -⟩ := w754151 D C σ _ _ y y' a k.1 k₁
  obtain ⟨β, w383048, w265582, rfl⟩ := v1 _ a' k₂
  have g : W.w300491 y' (x.comp μ) := fun b => (congrArg _ (σ.apply_symm_apply _)).mp ((r.w609940 σ).2 (.inl f) b b.2 y y' a _ k₁ c₁ (u b))
  have g' : W.w300491 (v159054 β y') (x.comp μ') := fun b =>
    (congrArg _ (σ.apply_symm_apply _)).mp ((r'.w609940 σ).2 (.inl f') b b.2 _ _ a' _ k₂ c₂ (u' b))
  have fx := w330311 A r.le f
  obtain ⟨c₀, e, q⟩ := (A.hk j j' _ _ w383048).2 y' g.v509008 (r.le.trans g.le) (r'.le.trans g'.le)
  exact ⟨β, ⟨w383048, w419333 ((v2 _ _ a' β k₂ w265582).2.2.1 p _ L rfl cp r.w955998.1.1 c₁ c₂) k.2.1,
    fun b => P.off σ _ _ β y y' a a' fx k.1 k₁ k₂ w265582 (k.2.2 b)⟩, y', g, g', q.trans (congrArg (· * _) (Matrix.ext fun b b' =>
      ((e b b').v584265 ((w043961 D C s K W _ H N A j j' σ _ _ β y y' a a' fx k.1 k₁ k₂ w265582).2.1 b b' _ (t _ _ (congrFun₂ (z.w871141 i) b b')))).trans
        (σ.apply_symm_apply _)))⟩
omit A P
theorem w822359 (c : w145145 p B) {n : ℤ} (h : ¬ (p : ℤ) ∣ n) {b : B} (e : (p : B) ∣ b - n) : IsUnit b := by
  obtain ⟨u, w, t⟩ := ((Nat.prime_iff_prime_int.1 Fact.out).coprime_iff_not_dvd.2 h).map (Int.castRingHom B)
  obtain ⟨r, e⟩ := e
  simp only [eq_intCast, Int.cast_natCast] at t
  refine isUnit_of_mul_isUnit_right (x := w) ?_
  convert Ideal.mem_jacobson_bot.1 (IsAdicComplete.le_jacobson_bot _ (Ideal.mem_span_singleton_self (p : B))) (w * r - u) using 1
  linear_combination t + w * e
theorem w517432 {x : ℂ} (h : x / p ∈ v.V) : v.V.valuation x < 1 := by
  rw [← mul_div_cancel₀ x (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero : (p : ℂ) ≠ 0), map_mul]
  exact (mul_le_of_le_one_right' ((v.V.valuation_le_one_iff _).2 h)).trans_lt v.lt
def w131897 (a : w289150 v C s L) (n : ℕ) (ζ : v.V) := {o : a.R × ℕ // o.1 ^ n = 1 ∧ ∀ x y E, a.w662836 x y E → x o.1 = ζ ^ o.2}
include A P
theorem w667821 (w619158 : w942839) (sat : w404137) {R : Type} [CommRing R] {δ : W.w704127 v L R} {a : w289150 v C s L} {ι : R →+* a.R} (h : v753664 a δ ι) :
    IsDomain a.R ∧ CharZero a.R ∧ (∀ (b : 𝓞 K) (u : W.S δ.j), u.1 = W.κ b → v.V.valuation (b : K) = 1 → IsUnit (ι (δ.φ u))) ∧
    ∃ q : ℕ, q.Coprime p ∧ ∀ n (ζ : v.V), n ≠ 0 → q ∣ n → IsPrimitiveRoot ζ n → ∀ x : a.R →+* v.V, (∀ o : w131897 a n ζ, x o.1.1 = ζ ^ o.1.2) →
      ∀ (b : δ.S) (c : w340002), b.1 = algebraMap _ _ c → (x (ι (δ.lam b)) : ℂ) = c := by
  obtain ⟨-, w293545, w723868, ⟨f, w368920, -⟩, -⟩ := (w619158 p _ R _ P.pr.1 δ.w779923).2 a.R ι h.cp
  have := δ.w779923.2.2
  have := (RingEquiv.ofBijective _ w723868).symm.toMulEquiv.isDomain _
  have w537118 := (sat D C s K W _ H N A p v P L R δ a ι h).1
  obtain ⟨x₀, y₀, E₀, w737203, -⟩ := w537118 1 fun u => one_ne_zero (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 u))
  have w684624 := (w427383 v x₀).charZero
  have ev : ∀ {x y E}, a.w662836 x y E → ∀ b : δ.S, W.w820043 y b (x (ι (δ.lam b))) := fun o => ((h.on _ _ _).1 o).1
  obtain ⟨q, w729349, t⟩ := w524655 (A := v.V) h.cp.2.1 (.of_finitePresentation (RingHom.Etale.iff_flat_and_formallyUnramified.1 w368920).2.2)
  refine ⟨w293545, w684624, fun b u e w => ?_, q, w729349, fun n ζ n0 ⟨m, e⟩ pr x k b c u => ?_⟩
  · obtain ⟨n, g⟩ := P.pr.2.2.2 _ (b : K).2 ((v.V.valuation_le_one_iff _).1 w.le)
    refine w822359 (n := n) h.cp.2.1 (fun ⟨m, e⟩ => (w517432 ?_).ne w) (by_contra fun c => ?_)
    · convert add_mem g (intCast_mem _ m) using 1
      have : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 P.pr.1.ne_zero
      rw [e]; push_cast; field_simp; ring
    obtain ⟨x, y, E, o, c⟩ := w537118 _ c
    have r := ev o (inclusion δ.w797567.le u)
    refine (w517432 g).ne (Eq.trans (congrArg _ ?_) ((v.V.valuation_eq_one_iff _).1 c))
    rw [map_sub, map_intCast, (A.w289787 r.1 b).v584265 (e ▸ r :)]
    rfl
  have : NeZero n := ⟨n0⟩
  have w : ∀ {x y E}, a.w662836 x y E → (x (ι (δ.lam b)) : ℂ) = c := fun o => (ev o b).v584265 (u ▸ A.w688498 (ev o b).1 c)
  refine (congrArg _ (t {x | ∃ y E, a.w662836 x y E} x₀ x (fun _ => v750018 P.pr.2.2.1.toIsHausdorff)
    (.of_ne_zero fun z => Nat.cast_ne_zero.2 P.pr.1.ne_zero (congrArg Subtype.val z : (p : ℂ) = 0)) (fun τ g r => ?_) _ ?_
    fun _ ⟨_, _, o⟩ => Subtype.ext ((w o).trans (w w737203).symm))).trans (w w737203)
  · have g : τ ^ n = 1 := by rw [e, pow_mul, g, one_pow]
    obtain ⟨i, -, z⟩ := pr.eq_pow_of_pow_eq_one (ξ := x₀ τ) (by rw [← map_pow, g, map_one])
    exact (k ⟨(τ, i), g, fun x y E o => (r x ⟨y, E, o⟩).trans z.symm⟩).trans z
  exact ((isAlgebraic_algHom_iff δ.S.subtype.toIntAlgHom Subtype.val_injective).1 (u ▸ ((IsFractionRing.isAlgebraic_iff ℤ ℚ w340002).2
    (Algebra.IsAlgebraic.isAlgebraic c)).algHom (algebraMap w340002 W.F).toIntAlgHom :)).algHom (ι.comp δ.lam).toIntAlgHom

end w581521.w167885.w358809
