import P.M78429
import P.M49271

namespace w439130.w906888.w487073.w451509
open w439130.V
open w439130.V.w618655 (w767388 w126701 Lift v383889 w855058 w634614 w003633 w448835)

def w015205 : Prop := ∀ G G', v383889 3 G G' → w984917 G → w731413 G'
def w971860 : Prop := ∀ G G', v383889 1 G G' → w855058 G w618655.v074912.v602443 → w855058 G w731413 → w349687 G'
def w863452 : Prop := ∀ G G', v383889 2 G G' → w634614 G → w349687 G → w050735 G'
def w329741 : Prop := ∀ G G', v383889 1 G G' → w855058 G w618655.v074912.v602443 → w855058 G w050735 → w902747 G'

structure w643253 : Prop where
  w630835 : w155274
  remainder : w407550
  denominator : w053831
  cancel : w668615
  w023846 : w643609
  w127927 : w610532
  w354250 : w224522
  place : w017911
  choice : w915604

open w618655.v477383 in
theorem w803010 (f : w643253) (w564485 : w966260.v542217.v483322) (w630204 : v748001.w895891) (fixed : v621234.v519249)
    (w364708 : v621234.w567295) (clear : v621234.w309416) (w424242 : v756704.w664717)
    (w572856 : ∀ (p : ℕ) [Fact p.Prime], w966260.w738162.w865998 p (w357961.w080701.w702044 p)) (height : w003633)
    (w156835 : w298177) (w378697 : w652234) (w215121 : w967222)
    (input : w344063) (w515110 : w395872) (trace : w591479) (weights : w004645)
    (base : w001826) (w833226 : w122168) (w518335 : w917330) (taylor : w744619)
    (w030589 : w513652) (family : w505106) (w960936 : w206877)
    (classes : w324776) (count : w283774) (w382262 : w807164) (wide : w225484)
    (short : w451143) (algebra : w451509.w487287) (w652370 : w451509.w542569)
    (w729032 : w059584) (merge : w451509.w546717) (w119037 : w451509.w467986)
    (lifts : w451509.w080762) (cover : w451509.w633369) (formula : w451509.w326947)
    (gate : w682526) : w015205 := by
  intro G G' hG hc
  have h₀ := hG.1
  have h₁ := h₀.w126701
  have h₂ := h₁.w126701
  have wi := h₀.w858901 0 fun _ h => wide f.w630835 _ _ h hc
  have al := h₀.w858901 0 fun _ h => algebra w564485 _ _ h
  have sp := h₀.w858901 0 fun _ h => w156835 _ _ h
  have sh := h₀.w858901 0 fun _ h => short f.w023846 f.remainder _ _ h
  have st := h₀.w858901 1 fun _ h => w652370 f.w630835 f.cancel _ _ h (wi.at h₀ 1) (al.at h₀ 1) (sh.at h₀ 1) (sp.at h₀ 1)
  replace st := (st.next h₀).next h₁
  replace sp := (sp.next h₀).next h₁
  have rj := h₁.w049585 fun _ h => w515110 _ _ h
  have ws := h₁.w049585 fun _ h => weights _ _ h
  have el := h₁.w049585 fun _ h => w030589 clear _ _ h
  have he := h₂.w858901 0 fun _ h => height _ _ h
  have w492569 := h₂.w858901 0 fun _ h => w378697 w564485 _ _ h
  have w845128 := h₂.w858901 1 fun _ h => w729032 f.w630835 _ _ h (w492569.at h₂ 1) (sp.at h₂ 1) (st.at h₂ 1)
  have w470490 := h₂.w858901 0 fun _ h => merge f.w127927 f.w354250 f.place _ _ h
  have w419095 := h₂.w858901 0 fun _ h => w215121 _ _ h
  have w530770 := h₂.w858901 0 fun _ h => input w564485 _ _ h (sp.at h₂ 0)
  have w425014 := h₂.w858901 2 fun _ h =>
    w119037 f.w630835 f.denominator _ _ h (w845128.at h₂ 2) (w470490.at h₂ 2) (w419095.at h₂ 2) (w530770.at h₂ 2) (he.at h₂ 2)
  have tr := h₂.w858901 0 fun _ h => trace _ _ h (rj.at h₂ 0)
  have w925231 := h₂.w858901 0 fun _ h => base _ _ h
  have fd := h₂.w858901 1 fun _ h => w833226 w630204 _ _ h (tr.at h₂ 1)
  have pf := h₂.w858901 3 fun _ h => cover f.w630835 lifts _ _ h (ws.at h₂ 3) (w925231.at h₂ 3) (fd.at h₂ 3) (w425014.at h₂ 3)
  have w309973 := h₂.w858901 0 fun _ h => w518335 fixed w364708 _ _ h
  have ta := h₂.w858901 1 fun _ h => taylor clear _ _ h (w309973.at h₂ 1)
  have fa := h₂.w858901 2 fun _ h => family _ _ h (ta.at h₂ 2) (el.at h₂ 2)
  have un := h₂.w858901 0 fun _ h => w960936 _ _ h
  have cc := h₂.w858901 0 fun _ h => classes _ _ h
  have cn := h₂.w858901 0 fun _ h => count _ _ h
  have w590779 := h₂.w858901 1 fun _ h => w382262 w424242 w572856 _ _ h (un.at h₂ 1)
  have cf := h₂.w858901 4 fun _ h => formula f.w630835 _ _ h (fa.at h₂ 4) (cc.at h₂ 4) (cn.at h₂ 4) (pf.at h₂ 4)
  exact ((h₂.w858901 5 fun _ h => gate f.w630835 f.choice _ _ h (w590779.at h₂ 5) (cf.at h₂ 5)).next h₂) _ hG.2

open w618655.Field in
theorem w350765 (w727006 : w249830) (w630835 : w155274) (dual : w866641) (w543663 : w850248.w248227)
    (ext : w850248.w469660) (w314268 : w850248.w044463) (minor : w850248.w608567)
    (w046266 : w972680.w573061) (free : w972680.w556898) (covers : w972680.w123252)
    (identities : w972680.w427214) (compare : v665907.w639977) (height : w003633)
    (tangent : w448835) (lift : w728494) (etale : w955944) (w381944 : w966245)
    (basis : w826350) (point : w975875) (w129731 : w907043) (deriv : w387619)
    (generator : w050876) (exchange : w701165) (tree : w355578)
    (model : w128635) (choice : w095271) (root : w734786) (contraction : w003817)
    (gate : w451509.w090488) (relation : w451509.w572251) (step : w451509.w247632) : w971860 := by
  intro G G' hG (la : w855058 G^[99 ^ 0] _) (w894435 : w855058 G^[99 ^ 0] _)
  have h₀ := hG.1
  have he := h₀.w858901 0 fun _ h => height _ _ h
  have ta := h₀.w858901 0 fun _ h => tangent _ _ h
  have w379032 := h₀.w858901 0 fun _ h => w381944 dual lift etale _ _ h (la.at h₀ 0)
  have w613781 := h₀.w858901 0 fun _ h => point _ _ h (la.at h₀ 0)
  have w156232 := h₀.w858901 1 fun _ h => w129731 _ _ h (la.at h₀ 1) (he.at h₀ 1)
  have de := h₀.w858901 0 fun _ h => deriv _ _ h (la.at h₀ 0)
  have ge := h₀.w858901 0 fun _ h => generator _ _ h (la.at h₀ 0)
  have ex := h₀.w858901 0 fun _ h => exchange _ _ h (la.at h₀ 0)
  have w097175 := h₀.w858901 1 fun _ h =>
    model free covers identities (tree w046266) _ _ h (la.at h₀ 1) (de.at h₀ 1) (ge.at h₀ 1) (ex.at h₀ 1)
  have ga := h₀.w858901 2 fun _ h => gate w630835 _ _ h (la.at h₀ 2) (w097175.at h₀ 2) (w894435.at h₀ 2)
  have w723876 := h₀.w858901 0 fun _ h => root _ _ h (la.at h₀ 0)
  have co := h₀.w858901 1 fun _ h =>
    contraction (choice w543663 ext) w314268 minor ext _ _ h (la.at h₀ 1) (de.at h₀ 1) (w723876.at h₀ 1)
  have sr := h₀.w858901 3 fun _ h => relation w727006 compare _ _ h (la.at h₀ 3) (w156232.at h₀ 3) (co.at h₀ 3) (ga.at h₀ 3)
  exact ((h₀.w858901 4 fun _ h => step w727006 (basis dual ext) _ _ h (la.at h₀ 4) (ta.at h₀ 4) (w379032.at h₀ 4) (w613781.at h₀ 4)
    (sr.at h₀ 4)).next h₀) _ hG.2

theorem w763276 (w727006 : w249830) (w483221 : w618655.w648276) (level : w631128) (final : w214198) :
    w863452 := fun G _ h next step =>
  final w727006 _ _ ((w483221 G h.1).2.2.2.2.2.2.2.2.2.2 1 _ h).2 (level w727006 G _ ⟨h.1, fun _ => le_rfl⟩ next step)

theorem w118543 (w727006 : w249830) (dual : w866641) (ext : w850248.w469660) (le : v665907.w472291)
    (euler : v878938.w449102) (sum : w874488.w739761) (count : w874488.w919304)
    (height : w003633) (tangent : w448835) (point : w618655.Field.w975875)
    (w129731 : w618655.Field.w907043) (w683356 : w618655.w798481.w093818)
    (w650267 : w618655.w798481.w775391) (zero : w618655.w798481.w681193) (w382262 : w618655.w798481.w856223)
    (w483221 : w618655.w798481.w805485) (frames : w315431) (quot : w703689) (normal : w065694)
    (w290733 : w787850) (w982453 : w039142) (w927919 : w803928) (field : w724341)
    (w135156 : w057562) (w342749 : w851057) : w329741 := by
  intro G G' hG (la : w855058 G^[99 ^ 0] _) (w733006 : w855058 G^[99 ^ 0] _)
  have h₀ := hG.1
  have he := h₀.w858901 0 fun _ h => height _ _ h
  have ta := h₀.w858901 0 fun _ h => tangent _ _ h
  have w613781 := h₀.w858901 0 fun _ h => point _ _ h (la.at h₀ 0)
  have w156232 := h₀.w858901 1 fun _ h => w129731 _ _ h (la.at h₀ 1) (he.at h₀ 1)
  have fr := h₀.w858901 1 fun _ h => frames w727006 le _ _ h (he.at h₀ 1) (ta.at h₀ 1) (w733006.at h₀ 1)
  have w814766 := h₀.w858901 2 fun _ h => quot w727006 _ _ h (he.at h₀ 2) (fr.at h₀ 2)
  have pl := h₀.w858901 0 fun _ h => w683356 _ _ h
  have ho := h₀.w858901 0 fun _ h => w650267 _ _ h
  have nb := h₀.w858901 3 fun _ h => normal w727006 euler _ _ h (w814766.at h₀ 3) (pl.at h₀ 3) (ho.at h₀ 3)
  have ga := h₀.w858901 4 fun _ h => w290733 w727006 _ _ h (nb.at h₀ 4)
  have w654577 := h₀.w858901 3 fun _ h => w982453 w727006 _ _ h (w814766.at h₀ 3)
  have nz := h₀.w858901 0 fun _ h => zero _ _ h (la.at h₀ 0)
  have w941228 := h₀.w858901 1 fun _ h => w382262 _ _ h (nz.at h₀ 1)
  have hy := h₀.w858901 5 fun _ h => w927919 w727006 _ _ h (w941228.at h₀ 5) (ga.at h₀ 5)
  have w511031 := h₀.w858901 2 fun _ h => field w727006 _ _ h (la.at h₀ 2) (w156232.at h₀ 2) (fr.at h₀ 2)
  have w910061 := h₀.w858901 0 fun _ h => w483221 _ _ h (la.at h₀ 0)
  have w985925 := h₀.w858901 3 fun _ h =>
    w135156 w727006 sum count _ _ h (la.at h₀ 3) (w613781.at h₀ 3) (w910061.at h₀ 3) (w511031.at h₀ 3)
  exact ⟨(fr.next h₀) _ hG.2, (ga.next h₀) _ hG.2, (w654577.next h₀) _ hG.2, (hy.next h₀) _ hG.2,
    w342749 dual ext _ ((w985925.next h₀) _ hG.2)⟩

theorem w317659 (w727006 : w249830) (w483221 : w618655.w648276) (base : w563477) (next : w618655.w789465)
    (size : w618655.w588281) (gate : w015205) (step : w971860) (w691511 : w863452) (w067306 : w329741) {B : ℕ → ℕ}
    (w166170 : w984917 B) : w902747 (w235124 B) := by
  obtain ⟨h₀, hc⟩ := base w727006 B w166170
  unfold w235124
  generalize w347205 B = G at h₀ hc
  have up : ∀ i j, v383889 i G (w126701^[i + j] G) := (w483221 _ h₀).2.2.2.2.2.2.2.2.2.1
  have good : ∀ i, w767388 (w126701^[i] G) := fun i => by
    induction i with
    | zero => exact h₀
    | succ i ih => rw [Function.iterate_succ_apply']; exact (w483221 _ ih).2.2.1
  have mid : ∀ i j, v383889 j (w126701^[i] G) (w126701^[j + i] G) := fun i j =>
    ⟨good i, fun b => by rw [Function.iterate_add_apply]⟩
  have hs : w349687 (w126701^[4] G) :=
    step _ _ (mid 3 1) (fun _ h => size _ _ ⟨h₀, h⟩) fun _ h => gate _ _ ⟨h₀, h⟩ hc
  have hn : w634614 (w126701^[4] G) := next _ _ ((w483221 _ h₀).2.2.2.2.2.2.2.2.2.2 0 _ (up 1 3)).1
  exact w067306 _ _ (mid 6 1) (fun _ h => size _ _ ⟨h₀, fun b => ((up 3 3).2 b).trans (h b)⟩)
    fun _ h => w691511 _ _ ⟨good 4, fun b => ((mid 4 2).2 b).trans (h b)⟩ hn hs

end w439130.w906888.w487073.w451509
