import P.M48252
import P.M28702

set_option autoImplicit false
noncomputable section
namespace w581521.w245920.M
open Matrix w581521.w234091 w581521.Z.v080436 PadicInt
open w810138 (w478944)
open w810138.F (v343061)
variable {p n j : ℕ} [hp : Fact p.Prime] {D : w063846} {C : D.v410370} {σ τ : w509195} {x x' y y' : w295602 D.n ℝ} {u w : ℕ → w427199 D.n ℤ} {M : ℕ}
  {γ : w473129 D.n}

def w293067 (j : ℕ) : w427199 n ℤ_[p] →+* w427199 n (ZMod (p ^ j)) := (toZModPow j).mapMatrix
def w744206 (N : ℕ) : w427199 n ℤ →+* w427199 n (ZMod N) := (Int.castRingHom _).mapMatrix
def v116123 : w427199 n ℤ →+* w427199 n ℤ_[p] := (Int.castRingHom _).mapMatrix
lemma w228847 (A : w427199 n ℤ) : w293067 j (v116123 (p := p) A) = w744206 _ A := Matrix.ext fun _ _ => map_intCast (toZModPow j) _
lemma w798179 {a b : w427199 n ℤ_[p]} : (∀ k k', (p : ℤ_[p]) ^ j ∣ a k k' - b k k') ↔ w293067 j a = w293067 j b := by
  simp only [← Ideal.mem_span_singleton, ← ker_toZModPow, RingHom.mem_ker, map_sub, sub_eq_zero]
  exact Matrix.ext_iff
lemma w915738 {a b : w427199 n ℤ_[p]} (h : ∀ j, w293067 j a = w293067 j b) : a = b := Matrix.ext fun k k' =>
  ext_of_toZModPow.1 fun j => congrFun (congrFun (h j) k) k'
lemma w222897 {i : ℕ} {a b : w427199 n ℤ_[p]} (l : i ≤ j) (h : w293067 j a = w293067 j b) : w293067 i a = w293067 i b :=
  w798179.1 fun k k' => (pow_dvd_pow _ l).trans (w798179.2 h k k')
lemma w205480 {a b : w427199 n ℤ_[p]} : w293067 j a = w293067 j b ↔ ∀ k k', ‖(a - b) k k'‖ ≤ (p : ℝ) ^ (-j : ℤ) := by
  simp only [← w798179, norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton, Matrix.sub_apply]
lemma w941031 {ε : ℝ} (e : 0 < ε) : ∃ j, ∀ a b : w427199 n ℤ_[p], w293067 j a = w293067 j b → ∀ k k', ‖(a - b) k k'‖ < ε :=
  (exists_pow_neg_lt p e).imp fun _ l _ _ h k k' => (w205480.1 h k k').trans_lt l
lemma v424999 : 0 < p ^ j := pow_pos hp.out.pos j
lemma w353001 : 0 < 3 * p ^ j := Nat.mul_pos three_pos v424999
variable {a b : w427199 D.n ℤ_[p]}
lemma mk_iff : w704268 C σ y y' a ↔ ∃ w, C.w180751 σ y y' w ∧ ∀ j, w293067 j a = w744206 _ (w (p ^ j)) :=
  exists_congr fun w => and_congr_right fun _ => forall_congr' fun j => (w798179 (b := v116123 (w (p ^ j)))).trans (by rw [w228847])
omit hp in
lemma w555095 (m : C.w180751 σ y y' u) {N : ℕ} (M0 : 0 < M) (d : N ∣ M) : w217210 N (u N) (u M) := (C.wf _ _ _ _ m).2.2.2.1 N M M0 d
omit hp in
lemma v584265 (m : C.w180751 σ y y' u) (m' : C.w180751 σ y y' w) {N : ℕ} (w314287 : 0 < N) : w217210 N (w N) (u N) := by
  obtain ⟨β, b, e, c⟩ := (w964141 C).v481252 m (one_mem _) ((w964983.P.v834731 y).symm ▸ m' :)
  obtain rfl : β = 1 := congrArg Subtype.val (w964983.P.v456095 L.w229411 dvd_rfl (C.wf _ _ _ _ m).2.1 ⟨β, b⟩ e.symm)
  simpa using c N w314287
lemma w981634 (m : C.w180751 σ y y' w) : ∃ a : w427199 D.n ℤ_[p], ∀ j, w293067 j a = w744206 _ (w (p ^ j)) := by
  have h : ∀ k k' i, (p : ℤ) ^ i ∣ w (p ^ (i + 1)) k k' - w (p ^ i) k k' := fun k k' i => by
    exact_mod_cast w125699 (w555095 m v424999 (pow_dvd_pow p i.le_succ)) k k'
  exact ⟨fun k k' => ofIntSeq _ (isCauSeq_padicNorm_of_pow_dvd_sub _ p (h k k')), fun j => Matrix.ext fun k k' =>
    toZModPow_ofIntSeq_of_pow_dvd_sub _ p (h k k') j⟩
lemma w668018 (h : w704268 C σ y y' a) (m : C.w180751 σ y y' u) (M0 : 0 < M) (d : p ^ j ∣ M) {A : w427199 D.n ℤ} (c : w217210 M (u M) A) :
    w293067 j a = w744206 _ A := by
  obtain ⟨w, m', e⟩ := mk_iff.1 h
  exact (e j).trans (w014140.1 (w917721 (v584265 m m' v424999) (w917721 (w555095 m M0 d) (w825642 d c))))
lemma w956600 (h : w704268 C σ y y' a) (h' : w704268 C σ y y' b) : a = b := h.elim fun _ m => w915738 fun _ =>
  (w668018 h m.1 v424999 dvd_rfl w608540).trans (w668018 h' m.1 v424999 dvd_rfl w608540).symm
lemma v935861 (h : w704268 C σ x y a) (h' : w704268 C τ y y' b) : w704268 C (τ * σ) x y' (b * a) := by
  obtain ⟨w, m, e⟩ := mk_iff.1 h
  obtain ⟨w', m', e'⟩ := mk_iff.1 h'
  exact mk_iff.2 ⟨_, C.mul _ _ _ _ _ _ _ m m', fun j => by rw [map_mul, map_mul, e, e']⟩
lemma mk_one (m : y ∈ D.X) (g : γ ∈ D.w499190 3) : w704268 C 1 y (v089970 γ y) (v116123 (p := p) γ.1) :=
  mk_iff.2 ⟨_, (w964141 C).one' m g, fun _ => w228847 _⟩
lemma w104479 (h : w704268 C σ y y' a) : ∃ b, w704268 C σ⁻¹ y' y b ∧ b * a = 1 := by
  obtain ⟨w, m, e⟩ := mk_iff.1 h
  obtain ⟨w', m', c⟩ := C.inv _ _ _ _ m
  obtain ⟨b, e'⟩ := w981634 (p := p) m'
  exact ⟨b, mk_iff.2 ⟨_, m', e'⟩, w915738 fun j => by
    rw [map_mul, e, e', ← map_mul, map_one, ← map_one (w744206 (p ^ j))]; exact w014140.1 (c _ v424999)⟩
lemma w242872 (h : w704268 C σ y y' a) : y ∈ D.X ∧ y' ∈ D.X := h.elim fun _ m => ⟨(C.wf _ _ _ _ m.1).1, (C.wf _ _ _ _ m.1).2.1⟩
lemma w042733 (g : γ ∈ D.w499190 3) (h : w704268 C σ y y a) (h' : w704268 C σ (v089970 γ y) (v089970 γ y) b) : b * v116123 γ.1 = v116123 γ.1 * a :=
  w956600 (σ := σ) (v935861 (mk_one (w242872 h).1 g) h' :) (v935861 h (mk_one (w242872 h).1 g) :)
lemma w829195 (g : γ ∈ D.w499190 3) (h : w704268 C σ y y a) : w704268 C σ (v089970 γ y) (v089970 γ y) (v116123 γ.1 * (a * v116123 γ⁻¹.1)) := by
  have := mk_one (C := C) (p := p) (w308752 g (w242872 h).1) (inv_mem g)
  rw [w303234] at this
  exact (v935861 (v935861 this h) (mk_one (w242872 h).1 g) :)
omit hp in
lemma w600122 {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (x : w295602 D.n R) :
    f.mapMatrix (ad D.L R x) = ad D.L R' (f ∘ x) := by
  ext i k; simp [ad, Matrix.sum_apply]
omit hp in
lemma w101144 {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (g : w427199 n R) (x : w295602 n R) :
    f ∘ (g *ᵥ x) = f.mapMatrix g *ᵥ (f ∘ x) := funext fun i => RingHom.map_mulVec f g x i
lemma w101371 (h : w704268 C σ y y' a) : Lie.v298013 D.L a := by
  obtain ⟨b, -, e⟩ := w104479 h
  obtain ⟨w, m, r⟩ := mk_iff.1 h
  refine ⟨⟨⟨a, b, mul_eq_one_comm.1 e, e⟩, rfl⟩, fun x => w915738 fun j => ?_⟩
  choose z hz using fun i => ZMod.intCast_surjective (toZModPow j (x i))
  have c : w744206 _ _ = w744206 _ _ := w014140.1 ((C.wf _ _ _ _ m).2.2.2.2 _ (v424999 (p := p) (j := j)) z).1
  rw [map_mul, map_mul, w744206, w600122, w600122, w101144, ← w744206, ← r, show Int.castRingHom _ ∘ z = toZModPow j ∘ x from funext hz] at c
  rw [map_mul, map_mul, w293067, w600122, w600122, w101144]
  exact c
omit hp in
lemma w526921 (M0 : 0 < M) (w654583 : 3 ∣ M) (z : σ (C.ζ M) = C.ζ M) (m : x ∈ D.X) {c₀} (n : C.θ M x c₀ ≠ 0)
    (h : ∀ i, σ (v343061 (C.θ M) c₀ x i) = v343061 (C.θ M) c₀ x i) : ∃ w, C.w180751 σ x x w ∧ w217210 M (w M) 1 := by
  obtain ⟨x', u, k, c⟩ := (C.ex M σ M0 w654583 z).1 x m
  have q := (C.ex M σ M0 w654583 z).2 _ _ _ k c
  obtain ⟨β, g, e⟩ := ((C.base M M0 w654583).1.sep _ q.2.1 _ m).1 (w416847 ((w949594 q _).2 n) n fun i => (h i).symm.trans (w217535 q _ i))
  have r := ((v674970 D (w964141 C) _ _ _ _ k).2.2.1 β (w912113 w654583 g)).1
  rw [← e] at r
  exact ⟨_, r, mul_one (1 : w427199 D.n ℤ) ▸ w587449 (w751940 g) c⟩
lemma w892288 {F : Subfield ℂ} (r : v542217 C F y) (f : ∀ z ∈ F, σ z = z) : ∃ a : w427199 D.n ℤ_[p], w704268 C σ y y a := by
  obtain ⟨c₁, n⟩ := Function.ne_iff.1 ((w462446 C).model.ne y r.1)
  obtain ⟨w, m, -⟩ := w526921 three_pos dvd_rfl (f _ r.2.1) r.1 n fun i => f _ (r.2.2 i c₁)
  exact (w981634 m).imp fun a e => mk_iff.2 ⟨w, m, e⟩

omit hp in
theorem rep (w499190 : Z.w681056) : w007165 := fun D C p _ => by
  classical
  refine ⟨fun σ y y' w m => (w981634 m).imp fun a e => ⟨mk_iff.2 ⟨w, m, e⟩, fun b h => w956600 h (mk_iff.2 ⟨w, m, e⟩)⟩,
    fun _ _ _ _ => w101371, fun F y r => ?_⟩
  choose! ρ h using fun σ f => w892288 (p := p) (σ := σ) r f
  refine ⟨ρ, h, w956600 (h 1 fun _ _ => rfl) (by simpa [w964983.P.v834731] using mk_one (C := C) (p := p) r.1 (one_mem _)),
    fun σ f τ g => w956600 (h _ fun z m => (congrArg σ (g z m)).trans (f z m)) (v935861 (h τ g) (h σ f)), fun ε e => ?_⟩
  obtain ⟨j, hj⟩ := w941031 (p := p) (n := D.n) e
  have w654583 := dvd_mul_right 3 (p ^ j)
  obtain ⟨c₀, n0⟩ := Function.ne_iff.1 ((C.base _ w353001 w654583).1.model.ne y r.1)
  obtain ⟨c₁, n1⟩ := Function.ne_iff.1 ((w462446 C).model.ne y r.1)
  refine ⟨insert (C.ζ (3 * p ^ j)) (Finset.univ.image (v343061 (C.θ (3 * p ^ j)) c₀ y)), fun a ha => ?_, fun σ f k => hj _ _ ?_⟩
  · rcases Finset.mem_insert.1 ha with rfl | ha
    · exact (C.base _ w353001 w654583).2.tower_top F
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
    exact ((w499190 D C _ 0 Fin.elim0 c₀ ⟨w353001, ⟨1, w654583, fun i => i.elim0⟩, fun i => i.elim0⟩ y r.1 n0).2 c₁ (.inl i) n1).ringHom_of_comp_eq
      (RingHom.codRestrict (Subalgebra.val _).toRingHom F fun x => Algebra.adjoin_le (S := { F.toSubring with
        algebraMap_mem' := fun r => SubfieldClass.ratCast_mem F r }) (by rintro _ ⟨i, rfl⟩; exact r.2.2 i c₁) x.2) (RingHom.id _)
      (fun x y c => Subtype.ext (congrArg Subtype.val c :)) rfl
  obtain ⟨w, m, c⟩ := w526921 w353001 w654583 (k _ (Finset.mem_insert_self _ _)) r.1 n0 fun i =>
    k _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  rw [w668018 (h σ f) m w353001 (dvd_mul_left _ _) c, map_one, map_one]

end w581521.w245920.M
