import P.M80017

set_option autoImplicit false
noncomputable section
namespace w581521.w260135.Ab
open Matrix w581521.L w581521.w418758 PadicInt w581521.w245920.M
open w810138 (v460876 toR v886128 w040329 w613553)
open E (w870640)
open w245920 (w509195 w704268 v729306)
open w234091.w236753 (v153280 w230028 w845736)
variable {n g l : ℕ} [hl : Fact l.Prime] {D : w063846} {C : D.v410370} {y : w295602 D.n ℝ} {U V : w508236 D.n} {ρ : w295602 D.n ℚ →ₗ[ℚ] v460876 g ℚ} {τ : w810138.w300491 g}
  {σ σ' : w509195} {a : w427199 D.n ℤ_[l]} {b b' : v460876 g ℤ_[l]} {k k' : w870640} (P : v921748 l)

def w510753 (j : ℕ) : v460876 g ℤ_[l] →+* v460876 g (ZMod (l ^ j)) := (toZModPow j).mapMatrix
lemma w529762 (h : ∀ j, w510753 j b = w510753 j b') : b = b' := Matrix.ext fun k k' => ext_of_toZModPow.1 fun j => congrFun (congrFun (h j) k) k'
lemma w342903 {j : ℕ} (h : w510753 j b = w510753 j b') : ∃ c, b - b' = (l : ℤ_[l]) ^ j • c := by
  choose c e using fun i i' => Ideal.mem_span_singleton.1 ((ker_toZModPow j).le
    ((map_sub _ _ _).trans (sub_eq_zero.2 (congrFun (congrFun h i) i')) : toZModPow j (b i i' - b' i i') = 0))
  exact ⟨of c, Matrix.ext e⟩
def w481345 (σ : w509195) (τ : w810138.w300491 g) (b : v460876 g ℤ_[l]) : Prop :=
  ∃ v, w810138.w180751 σ τ τ v ∧ w810138.w217070 3 (v 3) 1 ∧ ∀ j, w510753 j b = w810138.w645496.w293067 _ (v (l ^ j))
lemma w354424 {v} (m : w810138.w180751 σ τ τ v) : ∃ b : v460876 g ℤ_[l], ∀ j, w510753 j b = w810138.w645496.w293067 _ (v (l ^ j)) := by
  have h : ∀ k k' i, (l : ℤ) ^ i ∣ v (l ^ (i + 1)) k k' - v (l ^ i) k k' := fun k k' i => dvd_sub_comm.1 (by
    exact_mod_cast m.w555095 _ _ v424999 (pow_dvd_pow l i.le_succ) k k')
  exact ⟨fun k k' => ofIntSeq _ (isCauSeq_padicNorm_of_pow_dvd_sub _ l (h k k')), fun j => Matrix.ext fun k k' =>
    toZModPow_ofIntSeq_of_pow_dvd_sub _ l (h k k') j⟩
section
variable (l1 : w810138.v804937) (w079641 : w810138.v972529)
include l1 w079641
lemma w138995 (h : w481345 σ τ b) {v} (m : w810138.w180751 σ τ τ v) (c : w810138.w217070 3 (v 3) 1) (j : ℕ) : w510753 j b = w810138.w645496.w293067 _ (v (l ^ j)) :=
  h.elim fun _ h => (h.2.2 j).trans (w731828 l1 w079641 m h.1 c h.2.1 v424999)
lemma hom (i : C.w231743 k y) (le : k ≤ k') (h : ∀ σ ∈ w239167 k', ∃ v, w810138.w180751 σ τ τ v ∧ w810138.w217070 3 (v 3) 1) :
    ∃ (a : w239167 k' →* w427199 D.n ℤ_[l]) (b : w239167 k' →* v460876 g ℤ_[l]), ∀ σ, w704268 C σ.1 y y (a σ) ∧ w481345 σ.1 τ (b σ) := by
  choose a ha using fun σ : w239167 k' => w892288 (p := l) (F := k.toSubfield) ⟨i.1, i.2.2⟩ fun z m => σ.2 z (le m)
  choose v v1 v2 using fun σ : w239167 k' => h σ σ.2
  choose b hb using fun σ => w354424 (l := l) (v1 σ)
  have o := (w810138.w994896.w149037 l1 w079641 g).2 1 τ (v1 1).src (.inl (w810138.w645496.w205267.2 rfl))
  rw [(w079641 g).1, show v886128 (1 : w810138.w467740 g).1 = 1 from Matrix.map_one _ rfl rfl, ((w079641 g).2.2.1 τ).1] at o
  exact ⟨⟨⟨a, w956600 (ha 1) (by simpa [w964983.P.v834731] using mk_one (C := C) (p := l) i.1 (one_mem _))⟩, fun σ σ' =>
    w956600 (ha _) (v935861 (ha σ') (ha σ))⟩, ⟨⟨b, w529762 fun j => (w138995 l1 w079641 ⟨_, v1 1, v2 1, hb 1⟩ o (w810138.w645496.w205267.2 rfl) j).trans
      ((map_one _).trans (map_one _).symm)⟩, fun σ σ' => w529762 fun j => (w138995 l1 w079641 ⟨_, v1 _, v2 _, hb _⟩
        ((w810138.w994896.w149037 l1 w079641 g).1 _ _ _ _ _ _ _ (v1 σ') (v1 σ)) (w810138.w645496.w205267.2 (by
          rw [map_mul, w810138.w645496.w205267.1 (v2 σ), w810138.w645496.w205267.1 (v2 σ'), ← map_mul, mul_one])) j).trans (by
            simp only [map_mul, hb])⟩, fun σ => ⟨ha σ, _, v1 σ, v2 σ, hb σ⟩⟩
end
def w399938 : ℤ_[l] →+* ℂ := P.j.comp Coe.ringHom
lemma w481829 (a : ℤ_[l]) : w399938 P a ∈ P.O := (P.int a).2 a.2
lemma w928543 (z : ℂ) : ∃ j, (l : ℂ) ^ j * z ∈ P.O := by
  have m : ∀ j, (l : ℂ) ^ j ∈ P.O := fun j => pow_mem (natCast_mem _ l) j
  let V := P.O.ofLE ⟨⟨⟨⟨{z | ∃ j, (l : ℂ) ^ j * z ∈ P.O}, fun ⟨i, p⟩ ⟨j, q⟩ => ⟨i + j, by
    rw [pow_add, mul_mul_mul_comm]; exact mul_mem p q⟩⟩, 0, by simp⟩, fun ⟨i, p⟩ ⟨j, q⟩ => ⟨i + j, by
      convert add_mem (mul_mem (m j) p) (mul_mem (m i) q) using 1; ring⟩, 0, by simp⟩, fun ⟨i, p⟩ => ⟨i, by
        rw [mul_neg]; exact neg_mem p⟩⟩ fun z h => ⟨0, by rwa [pow_zero, one_mul]⟩
  have f : ∀ x : P.j.fieldRange, x.1 ∈ V := by
    rintro ⟨_, x, rfl⟩
    obtain ⟨j, h⟩ := pow_unbounded_of_one_lt ‖x‖ (Nat.one_lt_cast.2 hl.out.one_lt)
    refine ⟨j, ?_⟩
    rw [← map_natCast P.j, ← map_pow, ← map_mul, P.int, norm_mul, norm_pow, Padic.norm_p, inv_pow]
    exact inv_mul_le_one_of_le₀ h.le (by positivity)
  exact (IsIntegrallyClosed.isIntegral_iff.1 ((P.alg z).isIntegral.map_of_comp_eq (T := V) (P.j.fieldRange.subtype.codRestrict V f)
    (RingHom.id ℂ) rfl)).elim fun b e => (show b.1 = z from e) ▸ b.2
omit hl in
lemma w939971 {N : ℕ} {x z : w295602 n ℤ} : (∀ i, (N : ℤ) ∣ (x - z) i) ↔ w912599 (ZMod N) x = w912599 (ZMod N) z := w234091.w674209.w908368
omit hl in
lemma w942075 (R : Type) [CommRing R] (A : w427199 n ℤ) (x : w295602 n ℤ) : w912599 R (A *ᵥ x) = A.map (Int.castRingHom R) *ᵥ w912599 R x := w101144 _ A x
lemma v040221 {j : ℕ} {w : w427199 D.n ℤ} (h : w293067 j a = w744206 _ w) (x : w295602 D.n ℤ) : toZModPow j ∘ (a *ᵥ w912599 ℤ_[l] x) = w912599 _ (w *ᵥ x) := by
  rw [w101144, w089529, w942075]
  exact congrArg (· *ᵥ _) h
lemma w958999 {x z : w295602 n ℤ_[l]} (h : ∀ j, toZModPow j ∘ x = toZModPow j ∘ z) : x = z :=
  funext fun i => ext_of_toZModPow.1 fun j => congrFun (h j) i
lemma w245890 (a : w427199 n ℤ_[l]) (x : w295602 n ℤ) : a.map (w399938 P) *ᵥ w912599 ℂ x = w399938 P ∘ (a *ᵥ w912599 _ x) := by rw [w101144, w089529]; rfl
lemma v959090 (w753228 : w234091.w706953) (t : D.v970510 U y) (m : w704268 C σ y y a) : v015092 U ≤ (v015092 U).comap (a.map (w399938 P)).mulVecLin := by
  obtain ⟨w, m, r⟩ := mk_iff.1 m
  obtain ⟨Q, w087246, w105579⟩ := v609327 U
  refine w023700.2 fun x hx => ?_
  have e : v116123 Q *ᵥ a *ᵥ w912599 ℤ_[l] x = a *ᵥ w912599 ℤ_[l] x := w958999 fun j => by
    obtain ⟨z, w617143, w020316⟩ := w753228 D C σ y w U m t _ (v424999 (p := l) (j := j)) x hx
    rw [w101144, v040221 (r j), w939971.1 w020316, ← w293067, w228847]
    exact (w942075 _ Q z).symm.trans (congrArg _ (w105579 z w617143))
  change a.map (w399938 P) *ᵥ w912599 ℂ x ∈ v015092 U
  rw [w245890, ← e, w101144, pi_eq_sum_univ' (w399938 P ∘ _), mulVec_sum]
  refine sum_mem fun i _ => ?_
  rw [mulVec_smul]
  refine Submodule.smul_mem _ _ ?_
  rw [← w979631 (Int.castRingHom ℂ), show (w399938 P).mapMatrix (v116123 Q) = (Int.castRingHom ℂ).mapMatrix Q from
    Matrix.ext fun _ _ => map_intCast (w399938 P) _, ← w101144]
  exact w023700.1 le_rfl _ (w087246 _)
lemma w079250 (t1 : w700457) (m : w704268 C σ y y a) : v015092 (w476996 y) ≤ (v015092 (w476996 y)).comap (a.map (w399938 P)).mulVecLin := by
  obtain ⟨w, m', r⟩ := mk_iff.1 m
  refine w023700.2 fun x hx => ?_
  change a.map (w399938 P) *ᵥ w912599 ℂ x ∈ v015092 (w476996 y)
  rw [w245890, show a *ᵥ w912599 ℤ_[l] x = w912599 ℤ_[l] x from w958999 fun j => by
    rw [v040221 (r j), w089529]
    exact w939971.1 fun i => t1 D C σ y w m' x (w796401.1 (w663332 hx.2) y (w958473 (w242872 m).1).2.2) _ i v424999, w089529]
  exact w023700.1 le_rfl _ hx
lemma w198752 {j : ℕ} {a b : w427199 n ℤ_[l]} : (∀ i i', ‖v729306 a i i' - v729306 b i i'‖ ≤ ((l : ℝ) ^ j)⁻¹) ↔ w293067 j a = w293067 j b := by
  rw [w205480, _root_.zpow_neg, zpow_natCast]; rfl
lemma w779382 (s : σ ∈ w239167 k) (m : w704268 C σ y y a) : v750528 C k y P ≤ (v750528 C k y P).comap (a.map (w399938 P)).mulVecLin := Submodule.span_le.2 (by
  rintro _ ⟨u, G, x, ⟨σ', s', m'⟩, t, ⟨g1, g2⟩, rfl⟩
  obtain ⟨G, rfl⟩ : ∃ G₀, G = v729306 G₀ := ⟨fun i i' => ⟨G i i', sub_add_cancel (G i i') (u (l ^ 0) i i') ▸
    (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by simpa using t 0 i i') (Padic.norm_int_le_one _))⟩, rfl⟩
  obtain ⟨a', m₁, e⟩ := w104479 m
  replace e := mul_eq_one_comm.1 e
  obtain ⟨w, m₂, r⟩ := mk_iff.1 (v935861 (v935861 m₁ (mk_iff.2 ⟨u, m', fun j => ((w198752 (b := v116123 _)).1 (t j)).trans (w228847 _)⟩)) m)
  have q : ∀ a b : w427199 D.n ℤ_[l], v729306 (a * b) = v729306 a * v729306 b := fun a b => Matrix.map_mul (f := Coe.ringHom)
  have w087246 : v729306 (1 : w427199 D.n ℤ_[l]) = 1 := Matrix.map_one _ rfl rfl
  have e' : v729306 a * v729306 a' = 1 := by rw [← q, e, w087246]
  refine Submodule.subset_span ⟨w, _, v729306 a *ᵥ x, ⟨_, mul_mem s (mul_mem (show σ' ∈ w239167 k from s') (inv_mem s)), m₂⟩,
    fun j => (w198752 (b := v116123 _)).2 ((r j).trans (w228847 _).symm), ⟨?_, ?_⟩, (w101144 P.j (v729306 a) x).symm⟩
  · rw [← w087246] at g1 ⊢
    exact w198752.2 (by rw [map_mul, map_mul, w198752.1 g1, map_one, one_mul, ← map_mul, e, map_one])
  rw [show ad D.L ℚ_[l] (v729306 a *ᵥ x) = v729306 a * ad D.L ℚ_[l] x * v729306 a' from (w883293 Coe.ringHom (w101371 m).2).w819044 e' x]
  convert (g2.mul_left (v729306 a)).mul_right (v729306 a') using 2 with i
  rw [mul_smul_comm, smul_mul_assoc, show v729306 (a * (G * a')) - 1 = v729306 a * (v729306 G - 1) * v729306 a' by
    rw [q, q, mul_sub, sub_mul, mul_one, e', mul_assoc]]
  exact congrArg _ (Units.conj_pow ⟨_, _, e', mul_eq_one_comm.1 e'⟩ _ _))
omit hl in
lemma w908449 : v015092 (U ⊔ V) = v015092 U ⊔ v015092 V := le_antisymm (w121806 fun x m => by
  obtain ⟨u, p, v, q, rfl⟩ := Submodule.mem_sup.1 m
  rw [w969224, w836294, map_add]
  exact Submodule.add_mem_sup (Submodule.subset_span ⟨u, p, rfl⟩) (Submodule.subset_span ⟨v, q, rfl⟩))
  (sup_le (Submodule.span_mono (Set.image_mono fun _ => Submodule.mem_sup_left))
    (Submodule.span_mono (Set.image_mono fun _ => Submodule.mem_sup_right)))
lemma w990904 (w753228 : w234091.w706953) (t1 : w700457) (d : w070497 y U V) (s : σ ∈ w239167 k) (m : w704268 C σ y y a) :
    w833695 C k y P ⊔ v015092 V ≤ (w833695 C k y P ⊔ v015092 V).comap (a.map (w399938 P)).mulVecLin := by
  have w592866 : ∀ {A B : w943200 D.n ℂ}, A ≤ A.comap (a.map (w399938 P)).mulVecLin → B ≤ B.comap (a.map (w399938 P)).mulVecLin →
      A ⊔ B ≤ (A ⊔ B).comap (a.map (w399938 P)).mulVecLin := fun p q =>
    sup_le (p.trans (Submodule.comap_mono le_sup_left)) (q.trans (Submodule.comap_mono le_sup_right))
  refine w592866 ?_ (v959090 P w753228 d.1.1 m)
  rw [w833695, ← d.2.2.1, w908449]
  exact inf_le_inf (w592866 (v959090 P w753228 d.1.1 m) (v959090 P w753228 d.2.1 m)) (w592866 (w779382 P s m) (w079250 P t1 m))
omit hl in
lemma w502884 {m : ℕ} (h : ∀ a, w684624 a ∈ U → ∃ A, v886128 A = (m : ℚ) • ρ (w684624 a)) : ∃ B : Fin D.n → v460876 g ℤ,
    (∀ a, w684624 a ∈ U → v886128 (v153280 ℤ B a) = (m : ℚ) • ρ (w684624 a)) ∧ ∀ x ∈ v015092 U, v153280 ℂ B x = (m : ℂ) • w541791 ρ ℂ x := by
  obtain ⟨Q, w087246, w105579⟩ := v609327 U
  choose B hB using fun i => h _ (w087246 (Pi.single i 1))
  have e : ∀ a, w684624 a ∈ U → v886128 (v153280 ℤ B a) = (m : ℚ) • ρ (w684624 a) := fun a p => by
    rw [w234091.w236753.w608722, ← congrArg (fun a => ρ (w684624 a)) (w105579 a p), w234091.w680328]
    exact LinearMap.congr_fun (g := (m : ℚ) • ρ ∘ₗ (w234091.w277309 Q).mulVecLin) ((Pi.basisFun ℚ _).ext fun i => by
      rw [Pi.basisFun_apply, w234091.w236753.w875959, hB, w234091.w680328, show w684624 (Pi.single i 1) = _ from w979631 (Int.castRingHom ℚ) i]; rfl) _
  refine ⟨B, e, (w023700 (W := LinearMap.eqLocus (v153280 ℂ B) ((m : ℂ) • w541791 ρ ℂ))).2 fun a p => ?_⟩
  change v153280 ℂ B _ = (m : ℂ) • w541791 ρ ℂ _
  rw [w912599, ← w230028, ← w912599, ← w016148, w572096, w356792]
  ext i j
  simpa [v886128] using congrArg (Rat.cast : ℚ → ℂ) (congrFun (congrFun (e a p) i) j)
lemma w458558 (w753228 : w234091.w706953) (t : D.v970510 U y) {m : ℕ} (m0 : m ≠ 0) (h : ∀ a, w684624 a ∈ U → ∃ A, v886128 A = (m : ℚ) • ρ (w684624 a))
    (w845128 : w704268 C σ y y a) {u v} (mu : C.w180751 σ y y u) (hb : ∀ j, w510753 j b = w810138.w645496.w293067 _ (v (l ^ j))) (w412269 : v942538 U ρ u v) :
    ∀ x ∈ v015092 U, b.map (w399938 P) * w541791 ρ ℂ x = w541791 ρ ℂ (a.map (w399938 P) *ᵥ x) * b.map (w399938 P) := fun x hx => by
  obtain ⟨B, w747348, w583709⟩ := w502884 h
  obtain ⟨d, d0, w412269⟩ := w412269
  refine smul_right_injective _ ((Nat.cast_ne_zero (R := ℂ)).2 m0) (show (m : ℂ) • _ = (m : ℂ) • _ from ?_)
  rw [← mul_smul_comm, ← w583709 x hx, ← smul_mul_assoc, ← w583709 (a.map (w399938 P) *ᵥ x) (v959090 P w753228 t w845128 hx)]
  refine (w023700 (W := LinearMap.eqLocus (LinearMap.mulLeft ℂ (b.map (w399938 P)) ∘ₗ v153280 ℂ B) (LinearMap.mulRight ℂ (b.map (w399938 P)) ∘ₗ
    v153280 ℂ B ∘ₗ (a.map (w399938 P)).mulVecLin))).2 (fun x hx => ?_) hx
  have e : d • (b * v153280 _ B (w912599 _ x)) = d • (v153280 _ B (a *ᵥ w912599 _ x) * b) := (w529762 fun j => by
    have w314287 := Nat.mul_pos d0 (v424999 (p := l) (j := j))
    obtain ⟨z, w617143, w020316⟩ := w753228 D C σ y u U mu t _ w314287 x hx
    have c : ∀ x, w684624 x ∈ U → w684624 (m • x) ∈ U ∧ v886128 (d • v153280 ℤ B x) = (d : ℚ) • ρ (w684624 (m • x)) := fun x p => by
      rw [show w684624 (m • x) = (m : ℚ) • w684624 x from funext fun i => by simp [w684624], map_smul, ← w747348 x p]
      exact ⟨U.smul_mem _ p, w810138.w994896.w475960 d _⟩
    have := w810138.w645496.w205267.1 (w412269 _ v424999 _ _ _ _ (c x hx).1 (c z w617143).1 (fun i => by
      rw [mulVec_smul, ← smul_sub]; exact (w020316 i).mul_left m) (c x hx).2 (c z w617143).2)
    have r : ∀ x, w510753 j (v153280 _ B x) = v153280 _ B (toZModPow (p := l) j ∘ x) := fun x => w230028 _ x
    have r' : ∀ x, w810138.w645496.w293067 (l ^ j) (v153280 _ B x) = v153280 _ B (w912599 _ x) := fun x => w230028 _ x
    simp only [map_mul, map_nsmul, mul_smul_comm, smul_mul_assoc, r, r', hb, w089529] at this ⊢
    rwa [v040221 (w668018 w845128 mu w314287 (dvd_mul_left _ _) w234091.w608540), w939971.1 fun i => (Int.natCast_dvd_natCast.2 (dvd_mul_left _ d)).trans (w020316 i)])
  replace e : b * v153280 _ B (w912599 _ x) = v153280 _ B (a *ᵥ w912599 _ x) * b :=
    Matrix.ext fun p q => smul_right_injective ℤ_[l] d0.ne' (congrFun (congrFun e p) q)
  change b.map (w399938 P) * v153280 ℂ B (w912599 ℂ x) = v153280 ℂ B (a.map (w399938 P) *ᵥ w912599 ℂ x) * b.map (w399938 P)
  rw [w245890, ← w089529 (w399938 P), ← w230028, ← w230028, ← Matrix.map_mul, ← Matrix.map_mul, e]
lemma w884758 {M : Submodule ℤ_[l] (v460876 g ℤ_[l])} (h : ∀ j, ∃ B ∈ M, w510753 j b = w510753 j B) : b ∈ M :=
  (Submodule.Quotient.mk_eq_zero M).1 ((Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := v460876 g ℤ_[l] ⧸ M) (Ideal.span {(l : ℤ_[l])})
    (Ideal.span_singleton_ne_top p_nonunit)).le ((Submodule.mem_iInf _).2 fun j => by
      obtain ⟨B, m, e⟩ := h j
      obtain ⟨c, e⟩ := w342903 e
      rw [eq_add_of_sub_eq e, Submodule.Quotient.mk_add, (Submodule.Quotient.mk_eq_zero M).2 m, add_zero, Submodule.Quotient.mk_smul]
      exact Submodule.smul_mem_smul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) j) trivial))
variable (U ρ τ k) in
def w467740 (t : ℕ) : Prop := w810138.v699124 (ρ '' U) t ∧ ∀ A, v886128 A ∈ ρ '' U → ∀ N, 0 < N → ∃ B ∈ AddSubgroup.closure
  {w | ∃ σ v, (∀ a ∈ k, σ a = a) ∧ w810138.w180751 σ τ τ v ∧ w810138.w217070 3 (v 3) 1 ∧ w = v N}, w810138.w217070 N (t • A) B
lemma w395834 (l1 : w810138.v804937) (w079641 : w810138.v972529) {t : ℕ} (h : w467740 U ρ τ k t) {W : Submodule P.O (v460876 g ℂ)}
    (w : ∀ σ ∈ w239167 k, ∀ v, w810138.w180751 σ τ τ v → ∃ b, w481345 σ τ b ∧ b.map (w399938 P) ∈ W) :
    ∀ x ∈ v015092 U, w853093 P.O (w541791 ρ ℂ x) → (t : ℂ) • w541791 ρ ℂ x ∈ W := fun x hx o => by
  let φ : v460876 g ℚ →ₗ[ℚ] w613553 g × w613553 g → ℚ := ⟨⟨fun A p => A p.1 p.2, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  obtain ⟨Q, w087246, w105579⟩ := v609327 (U.map (φ ∘ₗ ρ))
  let M : Submodule ℤ_[l] (v460876 g ℤ_[l]) := ⟨W.toAddSubmonoid.comap (w399938 P).mapMatrix, fun c b m => show (c • b).map (w399938 P) ∈ W from Set.mem_of_eq_of_mem
    (Matrix.map_smul' (w399938 P) c b (map_mul (w399938 P))) (W.smul_mem ⟨_, w481829 P c⟩ m)⟩
  have r : ∀ j A, w510753 j ((Int.castRingHom ℤ_[l]).mapMatrix A) = w810138.w645496.w293067 (g := g) _ A := fun j A => Matrix.ext fun _ _ => map_intCast (toZModPow j) _
  have k : ∀ A, v886128 A ∈ ρ '' U → (t : ℂ) • A.map (Int.cast : ℤ → ℂ) ∈ W := fun A m => by
    have : (Int.castRingHom ℤ_[l]).mapMatrix (t • A) ∈ M := w884758 fun j => by
      obtain ⟨B, m, e⟩ := h.2 A m _ (v424999 (p := l) (j := j))
      obtain ⟨b, p, q⟩ := (AddSubgroup.closure_le ((M.toAddSubgroup.map (w510753 j).toAddMonoidHom).comap
        (w810138.w645496.w293067 (l ^ j)).toAddMonoidHom)).2 (by
          rintro _ ⟨σ, v, s, m, c, rfl⟩
          exact (w σ s v m).imp fun b p => ⟨p.2, w138995 l1 w079641 p.1 m c j⟩) m
      exact ⟨b, p, (r j _).trans ((w810138.w645496.w205267.1 e).trans q.symm)⟩
    exact Set.mem_of_eq_of_mem (y := (w399938 P).mapMatrix ((Int.castRingHom ℤ_[l]).mapMatrix (t • A))) (Matrix.ext fun i j =>
      ((map_intCast (w399938 P) (t * A i j)).trans ((Int.cast_mul _ _).trans (congrArg (· * _) (Int.cast_natCast t)))).symm) this
  have e : w541791 ρ ℂ x = ∑ q : w613553 g × w613553 g, w541791 ρ ℂ x q.1 q.2 • (of fun i j => Q (i, j) q).map (Int.cast : ℤ → ℂ) := by
    clear o
    induction hx using Submodule.span_induction with
    | mem x m =>
      obtain ⟨x, m, rfl⟩ := m
      obtain ⟨d, A, d0, e⟩ := w810138.w994896.w542386 (ρ x)
      have e' : ∀ i j, (A i j : ℂ) = d * ρ x i j := fun i j => by
        simpa [v886128] using congrArg (Rat.cast : ℚ → ℂ) (congrFun (congrFun e i) j)
      ext i j
      have := congrArg (Int.cast : ℤ → ℂ) (congrFun (w105579 (fun p => A p.1 p.2) ⟨(d : ℚ) • x, U.smul_mem _ m,
        congrArg φ ((map_smul _ _ _).trans e.symm)⟩) (i, j))
      simp only [mulVec, dotProduct, Int.cast_sum, Int.cast_mul, e', mul_left_comm _ (d : ℂ), ← Finset.mul_sum] at this
      simpa only [w572096, w356792, Matrix.sum_apply, Matrix.smul_apply, map_apply, of_apply, smul_eq_mul, mul_comm] using
        (mul_left_cancel₀ (Nat.cast_ne_zero.2 d0.ne') this).symm
    | zero => simp
    | add x z _ _ p q => simpa only [map_add, Matrix.add_apply, add_smul, Finset.sum_add_distrib] using congrArg₂ (· + ·) p q
    | smul c x _ p => simpa only [map_smul, Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum] using congrArg (c • ·) p
  rw [e, Finset.smul_sum]
  refine sum_mem fun q _ => ?_
  rw [smul_comm]
  obtain ⟨u, m, e⟩ := w087246 (Pi.single q 1)
  exact W.smul_mem ⟨_, o q.1 q.2⟩ (k _ ⟨u, m, Matrix.ext fun i j => (congrFun e (i, j)).trans (by simp [v886128])⟩)

end w581521.w260135.Ab
