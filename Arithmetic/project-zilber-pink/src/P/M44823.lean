import P.M04133

set_option autoImplicit false
noncomputable section
namespace w399838.C.w816299
open MvPolynomial hiding funext
open Matrix hiding map
open w581521 w581521.w704916 w581521.w704916.P Fintype
open w397618 (w534253 w340002)
open M (w467740 v132643 w618418)
open w060607 (w172116)
open scoped Classical
variable {T : w534253} {m : T.w558391} {R b N n : ℕ} {F : ℕ → ℕ} {x : T.X}

theorem v738330 (s : v132643 m b) (k : RingHom.ker (aeval m.z : MvPolynomial m.κ w340002 →ₐ[w340002] T.R) = .span {P | v071449 R P ∧ aeval m.z P = 0}) (l : R ≤ b)
    {u v : Fin n → T.R} (w592866 : ∀ j, w467740 m b (u j)) (w743629 : ∀ j, v j ∈ T.v062926 m.Γ) {c} (h : c ∈ m.χ) {e : ℕ} (w : m.v454453 c ^ e = ∑ j, v j * u j) :
    ∃ (e : ℕ) (v : Fin n → T.R), (∀ j, w467740 m (A 15 b) (v j)) ∧ m.v454453 c ^ e = ∑ j, v j * u j := by
  choose U w383021 w851666 using w592866
  choose V w844658 using fun j => (AlgHom.mem_range _).1 ((Algebra.adjoin_range_eq_range_aeval w340002 m.z).le ((m.full _).1 (w743629 j)))
  obtain ⟨r, y, g, p⟩ := Submodule.mem_span_set'.1 (k.le (show monomial c 1 ^ e - ∑ j, V j * U j ∈ _ by
    simp only [RingHom.mem_ker, map_sub, map_pow, map_sum, map_mul, ← w011656, w844658, ← w851666, w, sub_self]))
  obtain ⟨e, z, w617143, w020316⟩ := w142498 (f := Sum.elim U fun i => (g i).1) (c := Sum.elim V y) (e := e) s.1 s.2.1 (by simp)
    (Sum.rec w383021 fun i => w172116 (g i).2.1 l) (w015952 s h) (by
      rw [Fintype.sum_sum_type]; exact (congrArg _ p).trans (add_sub_cancel _ _))
  refine ⟨e, fun j => aeval m.z (z (.inl j)), fun j => ⟨_, w617143 _, rfl⟩, ?_⟩
  simpa only [Fintype.sum_sum_type, map_add, map_pow, map_sum, map_mul, ← w011656, Sum.elim_inl, Sum.elim_inr, ← w851666, fun i => (g i).2.2,
    mul_zero, Finset.sum_const_zero, add_zero] using congrArg (aeval m.z) w020316
theorem w585952 {a : w688233 m n} {f} (h : w878349 R m a (w467740 m R) f) (l : R ≤ b) : w878349 b m a (w467740 m b) f :=
  let ⟨e, p, Φ, q, r, t⟩ := h; ⟨e, p.trans l, Φ, q, w336246 r l, t⟩
theorem w548802 (s : w618418 m b) (w966260 : N ≤ b) (a : w688233 m n) (h : a.w231743 x) {f : w427199 N T.F} (o : ∀ i j, w878349 b m a (w467740 m b) (f i j)) : ∃ u,
    T.v593690 (b * N * (T.k * (T.n + 1) + 2)) u ∧ w467740 m (A 6 b) u ∧ T.φ f.det * T.ι (m.z (a.I 0) * m.J a.I) ^ (b * N) = T.ι u := by
  have r := w862962 s.1
  have : ∀ i j, ∃ Φ, T.v593690 (b * (T.k * (T.n + 1) + 2)) Φ ∧ w467740 m (A 3 b) Φ ∧ T.ι Φ = T.ι (m.z (a.I 0) * m.J a.I) ^ b * T.φ (f i j) := fun i j => by
    obtain ⟨e, p, Φ, -, q, d, t⟩ := o i j
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le p
    refine ⟨Φ * (m.z (a.I 0) * m.J a.I) ^ k, ?_, r.mul (r.le (i := 0) q) (r.pow (r.mul (j := 0) (w884938 (c := algebraMap w340002 T.R) s.1.1 (a.I 0))
      (s.2 a.I)) (w693945.v381367 (Nat.le_add_left _ _))), by rw [map_mul, map_pow, ← t]; ring⟩
    convert w280750 d (w519812 (w280750 (m.w617143 _) (w897069 a h)) k) using 1
    ring
  choose Φ d q t using this
  refine ⟨(of Φ).det, fun z y => ?_, r.det ((card_fin N).trans_le w966260) q, ?_⟩
  · simp only [AlgHom.map_det]
    rw [show (T.ev (z • y)).mapMatrix (of Φ) = z.1 ^ (b * (T.k * (T.n + 1) + 2)) • (T.ev y).mapMatrix (of Φ) from
      Matrix.ext fun i j => d i j z y, det_smul, card_fin, ← pow_mul, mul_right_comm]
  · rw [T.ι.map_det, T.φ.map_det, show T.ι.mapMatrix (of Φ) = T.ι (m.z (a.I 0) * m.J a.I) ^ b • T.φ.mapMatrix f from Matrix.ext t,
      det_smul, card_fin, ← pow_mul, mul_comm]

theorem w833063 (c2 : w240050.w599659) (el : w234091.w538196) (w408590 : w299484) (fs : w061410) (va : w026662) (pt : w188430) (w470490 : w156622) (ln : w510712) (fr : w640954) (ta : w589770) (hk : w804156)
    (gb : w850244) (kl : w849801) (g : w265480 F) (w853816 : M.w273120 F) (w536605 : M.w530540 F) (w446381 : w176375 F) (w630743 : w098734 F) (w367541 : w020478 F) : w081170 (w733626 F) := by
  intro T D o C m is R s l H ν 𝒬 E₀ R' q w942729 sh w296653 lR sq w321856
  obtain ⟨K⟩ := c2 D
  obtain ⟨μ⟩ := w470490 D K
  obtain ⟨ψ, w265582⟩ := ln T D o C m is K μ
  have B := w942729.2.1.1.1
  have n0 := w942729.2.1.1.2.1
  have w314287 : s.N ≤ R := sh.sz.1.1
  have du := fun a x h => v779951 (n := s.m) (x := x) g w853816 w446381 w536605 w942729.2.1 a h
  have l1 : F R ≤ F^[8] R := J.w844177 g (a := 1) (by decide) R
  have w079641 : A 30 (F^[8] R) ≤ w733626 F R := w276988.w283641 (k := 99) g R
  have w166225 : A 4 R' ≤ w733626 F R' := w276988.w283641 (i := 0) (k := 99) g R'
  have w285968 : 3 * R ≤ F R := (w693945.up (w693945.v665522 B (j := 0) (le_trans (by decide) B) le_rfl)).trans (g.le R)
  generalize F^[8] R = b at du l1 w079641
  have w101995 : 3 ≤ R := le_trans (by decide) B
  have w439038 : w618418 m b := ⟨w249396 w942729.2.1.1 (by omega), fun I => w336246 (w942729.2.1.2 I) (by omega)⟩
  have w924829 : b ≤ R' := ((w693945.v381367 le_rfl).trans w079641).trans lR
  suffices ∀ x, ∃ c 𝓔, ∃ a : v930451 o m H 𝒬 E₀, w704127 o ψ a.tov204123 a.P c 𝓔 ∧ (a.E = fun y => 𝓔.map (μ.val y)) ∧ T.ev x a.u ≠ 0 ∧
      w467740 m (A 7 b) a.u ∧ ↑a.cs = Set.range q ∧ ∃ ρ : Fin 2 ⊕ Option m.κ → a.A, w947586 (w733626 F R') ρ a.P 𝒬 ∧
      (∀ i, T.φ (ρ (.inl i)) = T.ι (algebraMap w340002 T.R (q i))) ∧ ∀ i, T.φ (ρ (.inr (some i))) = T.ι (m.z i) / T.ι (m.z (a.I 0)) by
    choose c 𝓔 a a2 a3 a1 w560602 w531508 using this
    obtain ⟨r, x, h⟩ := (pt T m s.m).2 (fun x => (a x).u) fun x => ⟨w310433 _, a1 x⟩
    refine ⟨r, fun i => a (x i), w265582.cm, fun i j g π p => by
      simpa only [a3] using w532320 w408590 va pt hk w265582 (a2 (x i)) (a2 (x j)) g π p, fun c k => ?_, fun j => w531508 _⟩
    obtain ⟨e, v, v1, v2⟩ := h c k
    obtain ⟨e, v, v1, v2⟩ := v738330 (w249396 w439038.1 (w693945.v381367 le_rfl)) (w853816 T m R w942729.2.1.1).1 (w693945.v381367 l1) (fun j => w560602 (x j)) v1 k v2
    exact ⟨e, v, fun j => w336246 (v1 j) ((w693945.up w693945.w400815.le).trans w079641), v2⟩
  intro x
  obtain ⟨a₀, w273546⟩ := ((va T).2.2 m s.m).1 (w296653.1.trans o.can.2.symm) x
  obtain ⟨c, hc, w510753⟩ := w265582.co _ a₀
  obtain ⟨L, w060990, hL, -⟩ := (va T).1 m.Γ x
  replace hL : ∀ f, f ∈ L ↔ ∃ z, Val m.Γ x f z := fun f => ⟨fun h => ⟨_, (hL _ _).2 ⟨h, rfl⟩⟩, fun ⟨_, h⟩ => ((hL _ _).1 h).1⟩
  obtain ⟨P₀, w, β, w556616, hs, w733923, -, hw⟩ := gb T D o m K μ ψ _ a₀ c x L w265582 hc w510753 w273546 hL s E₀ w296653
  obtain ⟨τ, w523274⟩ := ta D s l H ν 𝒬 E₀ sh.tow681938 w296653 T o m K μ ψ a₀ c x L P₀ _ w265582 w510753 w273546 hL w556616 w733923
  obtain ⟨w456038, w475049⟩ := kl D K μ _ c _ L P₀ _ _ w733923
  choose G w979360 G2 using fun u a (h : u.length ≤ 3) j => w630743 T D o C m is R s E₀ K μ ψ a₀ c w942729 w296653 w265582 ⟨x, w273546⟩ hc w510753 u a (w j) (β j) h
    ((hw j).1.trans (by decide))
  have w172155 := w367541 T D o C m is R s E₀ K μ ψ a₀ c w942729 w296653 w265582 ⟨x, w273546⟩ hc w510753 l H ν 𝒬 sh w β fun i => (hw i).1
  replace w979360 : ∀ u a h, ψ ∘ G u a h = c.row u a ᵥ* ((w825663 D.L μ.M)⁻¹ * (of fun i => c.row (w i) (β i))ᵀ) := fun u a h =>
    funext fun j => (w979360 u a h j).trans (by rw [v376252, dotProduct_mulVec, ← vecMul_vecMul]; rfl)
  generalize (of fun i => c.row (w i) (β i)) = 𝓔 at w733923 w523274 w456038 w979360 w172155
  obtain ⟨Z, w617143, w020316⟩ : ∃ Z : w427199 s.N T.F, Z.det ∈ L ∧ 𝓔 * ((w825663 D.L μ.M)⁻¹ * 𝓔ᵀ * Z.map ψ) = 1 :=
    ⟨_, (congrArg (· ∈ L) (L.subtype.map_det (of fun i j => (P₀.c i * P₀.c j).trace))).mp (Subtype.prop _),
      by simp only [← Matrix.mul_assoc]; exact w456038⟩
  have w636601 : ∀ u a h k, (P₀.w324956 u a k : T.F) = (G u a h ᵥ* Z) k := fun u a h k => ψ.injective (by
    rw [ψ.map_vecMul, w979360, ← w474364 w733923, vecMul_vecMul, vecMul_vecMul, w020316, vecMul_one]; rfl)
  let f : w427199 s.N T.F := of fun i => G (w i) (β i) ((hw i).1.trans (by decide))
  have w001209 : f * Z = 1 := Matrix.ext fun i k => (w636601 _ _ _ k).symm.trans (by
    rw [(hw i).2.1, Pi.single_apply, one_apply, apply_ite Subtype.val]; exact if_congr eq_comm rfl rfl)
  have w590779 : ∀ i j, w878349 b m a₀ (w467740 m b) (f i j) := fun i j => w585952 (G2 _ _ _ j) l1
  clear_value f
  have fd : Z.det * f.det = 1 := by rw [mul_comm, ← det_mul, w001209, det_one]
  obtain ⟨u, u1, w780697, w991243⟩ := w548802 w439038 (by omega) a₀ w273546 w590779
  replace w991243 : T.φ Z.det * T.ι u = T.ι (m.z (a₀.I 0) * m.J a₀.I) ^ (b * s.N) := by rw [← w991243, ← mul_assoc, ← map_mul, fd, map_one, one_mul]
  obtain ⟨k, w083904, w349351⟩ := ((m.w715738 _).1 ⟨x, rfl⟩).1
  obtain ⟨a, ρ, υ, rfl, w766109, w592866, cs, w044465, r1, r2, h⟩ := ring pt w439038 a₀ w273546 w083904 (by
      rw [w534253.w558391.v454453, Finsupp.prod, map_prod]
      exact Finset.prod_ne_zero_iff.2 fun i p => (map_pow _ _ _).trans_ne (pow_ne_zero _ (w349351 i p)))
    (((hL _).1 w617143).elim fun _ v => right_ne_zero_of_mul ((v939105 v (w991243.trans (map_pow _ _ _).symm)).trans_ne
      ((map_pow _ _ _).trans_ne (pow_ne_zero _ w273546)))) u1 (w693945.v665522 w439038.1.1 (j := 0) le_rfl (w314287.trans (by omega : R ≤ b))) w780697 (w079641.trans lR)
    (by simp; omega) sq (fun z p => w321856 z (w060607.w758391 p w079641)) (du a₀ x w273546)
  obtain ⟨e1, e2, w694113, w033666⟩ := h _ rfl
  have w966260 : card (Fin s.N) ≤ b := by simp; omega
  have S := w209509 (c := w278668 T) (ρ := υ) w439038.1.1 (by simp; omega)
  have sZ : ∀ i j, w299855 b (w278668 T) υ 13 (Z i j) := fun i j => by
    rw [show Z = Z.det • f.adjugate by
      rw [← mul_one f.adjugate, ← w001209, ← mul_assoc, adjugate_mul, smul_mul_assoc, one_mul, smul_smul, fd, one_smul]]
    exact S.mul (S.le (w033666 _ w991243)) (S.v179057 w966260 (fun i j => w694113 _ (w590779 i j)) i j)
  have w527557 : ∀ u a, u.length ≤ 3 → ∀ k, w299855 b (w278668 T) υ 15 (P₀.w324956 u a k) := fun u a h k =>
    (w636601 u a h k).symm ▸ S.v580090 w966260 (fun j => S.le (w694113 _ (w585952 (G2 u a h j) l1))) fun j => sZ j k
  obtain ⟨w800940, sc⟩ := w423829 (S.v663963 L.subtype) (by omega) (a.hn.trans_le w439038.1.2.2.2.1) w556616 (fun i j y p t =>
    (congrArg (w299855 b _ υ _) ((hs i).2 y)).mpr ((e2 i).2.2 j _ (by omega) t)) w527557
    (fun b p q => Subtype.ext (ψ.injective (w475049 b p q))) fun i => ⟨_, _, (hw i).1, (hw i).2.1⟩
  have sτ : ∀ Q ∈ 𝒬, (τ Q).totalDegree ≤ R ∧ ∀ e, w299855 b (w278668 T) υ 24 ((τ Q).coeff e) := fun Q p => by
    obtain ⟨W, v⟩ := (mem_range_map_iff_coeffs_subset (f := ψ)).2 fun y t =>
      let ⟨e, _, t⟩ := mem_coeffs_iff.1 t; let ⟨y, _, z⟩ := w172155 Q p e; ⟨y, z.trans t.symm⟩
    have d : W.totalDegree ≤ R := ((Finset.sup_mono ((support_map_of_injective W ψ.injective).ge.trans_eq (congrArg _ v))).trans
      (w952782 _ _ Q)).trans (sh.sz.2.2.2.2 Q p).1
    have t : map L.subtype (τ Q) = w582664 (.id _) Z W := map_injective ψ ψ.injective (by
      rw [MvPolynomial.map_map, w388901, RingHom.comp_id, ← w092143 ψ, v, ← w759329, Matrix.mul_assoc (E₀.map _), Matrix.mul_assoc (E₀.map _), w759329,
        ← w523274 Q p, ← w759329, w020316, w159461])
    refine ⟨((Finset.sup_mono ((support_map_of_injective _ L.subtype_injective).ge.trans_eq (congrArg _ t))).trans (w952782 _ _ W)).trans d,
      fun e => (congrArg (w299855 b _ υ _) ((coeff_map L.subtype _ e).symm.trans (congrArg (·.coeff e) t))).mpr (w159527 w439038.1.1 (by simp; omega)
        (d.trans (by omega)) (fun e => ?_) sZ e)⟩
    obtain ⟨y, w223984, y2⟩ := w172155 Q p e
    rw [ψ.injective ((coeff_map ψ W e).symm.trans ((congrArg (·.coeff e) v).trans y2.symm))]
    exact S.le (w694113 _ (w585952 w223984 l1))
  have st : ∀ i, w299855 b (w278668 T) υ 30 (P₀.t i) := fun i => (hs i).1.symm ▸ S.le (e2 i).1
  have w029510 : ∀ i, w299855 b (w278668 T) υ 30 (P₀.h i) := fun i => (S.v663963 L.subtype).w226452 ((hw i).2.2.imp_right .inr)
  obtain ⟨w785716, ex, al⟩ := (pt T m s.m).1 a
  have le : a.A ≤ L := fun f p => (hL f).2 ⟨_, (ex x w766109).choose_spec.2 ⟨f, p⟩⟩
  have mem : ∀ {y : L}, w299855 b (w278668 T) υ 30 y → y ∈ (Subring.inclusion le).range := fun p => ⟨⟨_, (e1 _ p).1⟩, rfl⟩
  obtain ⟨P, ok, up⟩ := w803181 (P := { P₀ with τ := τ }) ⟨w556616.1, w556616.2, w556616.3, w556616.4, w556616.5, w556616.6, w556616.7⟩ 𝒬 (Subring.inclusion_injective le)
    (fun i => ⟨mem (st i), fun j => ⟨mem (S.le (w527557 [] i (by simp) j)), fun k => mem (S.le (w800940 i j k))⟩⟩)
    (fun i => ⟨mem (w029510 i), fun j k => mem (S.le (sc i j k))⟩) (fun Q p e => mem (S.le ((sτ Q p).2 e)))
    (fun i f => ⟨⟨_, a.st i _ f.2⟩, Subtype.ext ((hs i).2 (Subring.inclusion le f)).symm⟩) fun i => ⟨_, _, (hw i).2.1⟩
  have dt : w704127 o ψ a P c 𝓔 := ⟨ok, fun b => ⟨(congrArg Subtype.val (up.2.2.2.2 b).1).symm.trans (hs b).1,
    fun f => (congrArg Subtype.val ((up.2.2.2.2 b).2.2 f)).symm.trans ((hs b).2 _)⟩, hc, w510753,
    (w638031 (φ := ψ.comp L.subtype) up ⟨w733923.1, w733923.2⟩ :)⟩
  have w801325 : w257410 P.τ (ψ.comp a.A.subtype) 𝓔 𝒬 E₀ := fun Q q => by
    rw [← w523274 Q q, show τ Q = _ from up.2.2.2.1 Q q, ← w092143 (ψ.comp L.subtype), MvPolynomial.map_map, w092143]; rfl
  have w574061 : ∀ {y : a.A} {y' : T.F}, w299855 b (w278668 T) υ 30 y' → y' = y → w901829 (w733626 F R') ρ y := fun p t =>
    (e1 _ (t ▸ p)).2.imp fun _ v => ⟨⟨v.1.1.trans w166225, fun e => (v.1.2 e).trans (Nat.cast_le.2 w166225)⟩, v.2⟩
  obtain ⟨p1, p2, w042049, w182631, w682313⟩ := up
  exact ⟨c, 𝓔, w541131 el w408590 fs va pt fr hk w265582 sh.tow681938 w296653 dt w801325 w766109 (fun a P => T.ev x a.u ≠ 0 ∧ w467740 m (A 7 b) a.u ∧ ↑a.cs = Set.range q ∧
    ∃ ρ : Fin 2 ⊕ Option m.κ → a.A, w947586 (w733626 F R') ρ P 𝒬 ∧ (∀ i, T.φ (ρ (.inl i)) = T.ι (algebraMap w340002 T.R (q i))) ∧
      ∀ i, T.φ (ρ (.inr (some i))) = T.ι (m.z i) / T.ι (m.z (a.I 0))) ⟨w766109, w592866, cs, ρ, ⟨⟨w044465.1.trans w166225, w044465.2.1, fun w y w' y' t =>
      w044465.2.2 w y w' y' fun P Q p r => t P Q (w172116 p w166225) (w172116 r w166225)⟩, fun i => ⟨w574061 (st i) (congrArg Subtype.val (w682313 i).1),
      fun t => w574061 (S.le ((e2 i).2.1 t)) ((dt.w994966 i).2 _).symm, fun j => ⟨w574061 (S.le (w527557 [] i (by simp) j)) (congrArg (fun M => (M i j).1) p2),
      fun k => w574061 (S.le (w800940 i j k)) (congrArg (fun M => (M j k).1) (w682313 i).2.1)⟩⟩, fun i => ⟨w574061 (w029510 i) (congrArg (fun M => (M i).1) p1),
      fun j k => w574061 (S.le (sc i j k)) (congrArg (fun M => (M j k).1) (w042049 i))⟩, fun Q p => ⟨((Finset.sup_mono ((support_map_of_injective _
        (Subring.inclusion_injective le)).ge.trans_eq (congrArg _ (w182631 Q p).symm))).trans (sτ Q p).1).trans ((w693945.v381367 (by omega)).trans w166225),
      fun e => w574061 (S.le ((sτ Q p).2 e)) (congrArg Subtype.val ((congrArg (·.coeff e) (w182631 Q p)).trans (coeff_map _ _ e)))⟩⟩, r1, r2⟩⟩

end w399838.C.w816299
