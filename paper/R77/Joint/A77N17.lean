import Sieve76

/-! For each of nine pair prices, subdivide both bands into 32 intervals.
The certified left and right weights give a lower bound on mass and an
upper bound on its first logarithmic moment. The concavity of the lower
sieve kernel then gives a minorant on the whole rectangle. Keep the
moduli, levels and shared progression error bound of B76N17. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
open scoped Classical
namespace Article169.A77N17
open Finset Real Sift Charge55 GoldbachBelowTwo.Sieve
open private Article169.R66A14.edge Article169.R66A14.vertex Article169.R66A14.chord
  Article169.R66A14.certified Article169.R66A14.level Article169.R66A14.ps
  Article169.R66A14.range_gap Article169.R66A14.width Article169.R66A14.gap
  Article169.R66A14.x0 Article169.R66A14.ap Article169.R66A14.X from R66A14
open private Article169.BQ11.poly Article169.BQ11.poly_le Article169.BQ11.product_eq
  Article169.BQ11.early from Route60.Q11
open private Article169.R66A03.moment Article169.R66A03.block from R66A03
open private Article169.BP08.eps_le from Route59.P08
attribute [local irreducible] Mertens52.eps
variable {N p q i j k l : ℕ} {a b x y : ℝ}

local notation "ed" => Article169.R66A14.edge
local notation "bl" => Article169.R66A03.block
local notation "X" => Article169.R66A14.X
local notation "sz" => V04.size

private def steps : ℕ := 32
private def pt (i k : ℕ) : ℚ := ed i + (ed (i+1) - ed i) * k / steps
private def weights (i k : ℕ) : ℕ × ℕ :=
  (([[(3218864313, 3211975935), (3198274543, 3191474111), (3177946617, 3171232243), (3157875321, 3151245667), (3138056090, 3131509321), (3118484167, 3112018573), (3099154664, 3092769153), (3080063387, 3073756326), (3061206014, 3054975702), (3042578027, 3036423297), (3024175259, 3018094983), (3005993934, 2999986442), (2988029818, 2982094004), (2970279340, 2964413527), (2952738338, 2946941638), (2935403291, 2929674503), (2918270668, 2912608469), (2901336749, 2895740237), (2884598275, 2879066211), (2868051863, 2862583075), (2851694268, 2846287528), (2835522076, 2830176585), (2819532266, 2814247014), (2803721867, 2798495673), (2788087753, 2782919710), (2772627143, 2767516062), (2757336993, 2752282056), (2742214449, 2737214955), (2727256925, 2722311877), (2712461795, 2707570098), (2697826234, 2692987207), (2683347793, 2678560531)],
    [(2154638164, 2151553060), (2145392949, 2142334472), (2136226736, 2133194542), (2127138698, 2124132087), (2118127546, 2115146418), (2109192398, 2106236474), (2100332478, 2097401121), (2091546561, 2088639704), (2082833846, 2079951177), (2074193398, 2071334658), (2065624293, 2062789284), (2057125771, 2054314058), (2048696898, 2045908185), (2040336703, 2037570935), (2032044565, 2029301257), (2023819619, 2021098370), (2015660880, 2012961639), (2007567627, 2004890192), (1999539284, 1996883038), (1991574799, 1988939685), (1983673514, 1981059273), (1975834534, 1973241202), (1968057351, 1965484510), (1960341207, 1957788507), (1952685453, 1950152417), (1945089153, 1942575772), (1937551706, 1935057792), (1930072442, 1927597787), (1922650724, 1920195055), (1915285796, 1912849033), (1907977142, 1905558939), (1900724065, 1898324191)],
    [(1958734856, 1956185971), (1951091482, 1948562489), (1943507610, 1940998114), (1935982258, 1933492450), (1928515168, 1926044401), (1921105366, 1918653605), (1913752293, 1911319307), (1906455132, 1904041029), (1899213691, 1896817690), (1892026928, 1889649075), (1884894353, 1882534438), (1877815340, 1875473187), (1870789213, 1868464798), (1863815607, 1861508455), (1856893748, 1854603767), (1850023355, 1847749869), (1843203366, 1840946691), (1836433379, 1834193522), (1829713195, 1827489465), (1823041808, 1820834443), (1816418843, 1814227766), (1809844099, 1807668586), (1803316513, 1801156929), (1796835894, 1794691967), (1790401897, 1788273040), (1784013525, 1781900152), (1777670884, 1775572222), (1771373013, 1769289246), (1765119628, 1763050559), (1758910074, 1756855879), (1752744234, 1750704401), (1746621459, 1744595863)],
    [(957794013, 957192788), (955962448, 955364186), (954138466, 953541967), (952320859, 951727257), (950510723, 949918883), (948706736, 948118086), (946910423, 946323266), (945120362, 944535765), (943337463, 942754598), (941560742, 940980671), (939791033, 939213076), (938027808, 937452265), (936271302, 935697929), (934521457, 933950052), (932777917, 932208916), (931041104, 930474027), (929310618, 928745712), (927586302, 927024056), (925868794, 925308351), (924157371, 923599248), (922452645, 921896066), (920753869, 920199481), (919061100, 918509367), (917375210, 916824785), (915695164, 915146700), (914020740, 913475266), (912353093, 911809263), (910691467, 910149379), (909035937, 908495473), (907385760, 906848221), (905742137, 905206359), (904104357, 903570532)],
    [(984462528, 983826787), (982528281, 981894481), (980600950, 979970419), (978681510, 978053539), (976769563, 976144150), (974865380, 974241894), (972968373, 972347271), (971078631, 970460106), (969196414, 968580054), (967321128, 966707623), (965453388, 964842115), (963592959, 962983681), (961739269, 961132809), (959892975, 959288761), (958053365, 957452166), (956221489, 955621895), (954395983, 953799229), (952577778, 951983159), (950766442, 950174037), (948961747, 948372012), (947164211, 946576489), (945373509, 944787715), (943589538, 943005716), (941811887, 941230826), (940041434, 939462093), (938277159, 937700460), (936519875, 935945041), (934769028, 934196315), (933024305, 932454521), (931286707, 930718587), (929555336, 928989337), (927830077, 927266814)],
    [(1542890374, 1541310691), (1538143998, 1536574011), (1533426479, 1531866610), (1528738198, 1527187576), (1524078401, 1522537135), (1519446855, 1517915000), (1514843235, 1513320982), (1510267482, 1508754633), (1505719504, 1504215544), (1501198874, 1499703646), (1496704855, 1495219185), (1492238104, 1490761023), (1487797690, 1486329611), (1483383800, 1481924291), (1478996095, 1477544935), (1474634065, 1473191591), (1470297736, 1468863778), (1465986685, 1464561468), (1461701079, 1460284050), (1457440343, 1456031658), (1453204552, 1451803783), (1448993079, 1447600621), (1444806004, 1443421668), (1440643099, 1439266732), (1436504201, 1435135561), (1432388885, 1431028169), (1428296837, 1426944464), (1424228580, 1422883524), (1420183041, 1418846023), (1416160736, 1414831055), (1412160974, 1410838922), (1408183643, 1406869353)],
    [(1591261743, 1589581052), (1586213681, 1584543426), (1581197395, 1579537780), (1576212787, 1574563610), (1571259584, 1569620594), (1566337053, 1564708876), (1561445632, 1559827440), (1556584739, 1554976294), (1551753753, 1550155492), (1546952699, 1545364451), (1542181323, 1540602873), (1537439442, 1535870396), (1532726326, 1531167210), (1528042039, 1526492720), (1523386491, 1521846491), (1518759145, 1517228540), (1514160029, 1512638327), (1509588450, 1508076037), (1505044347, 1503541231), (1500527662, 1499033473), (1496038036, 1494552633), (1491574832, 1490098864), (1487138512, 1485671229), (1482728647, 1481269685), (1478344618, 1476894384), (1473986317, 1472544974), (1469653839, 1468220906), (1465346833, 1463922081), (1461064860, 1459648493), (1456807768, 1455399855), (1452575368, 1451175922), (1448367816, 1446976110)],
    [(982558049, 981922657), (980630598, 979998488), (978711381, 978081160), (976798981, 976171999), (974894700, 974269618), (972997440, 972375026), (971107811, 970487528), (969225048, 968607802), (967350110, 966734806), (965482067, 964869384), (963621204, 963011168), (961767995, 961159602), (959921542, 959315500), (958082180, 957478446), (956249396, 955648871), (954424445, 953825442), (952605646, 952009757), (950794143, 950200595), (948989717, 948398096), (947191833, 946602716), (945401229, 944813641), (943616748, 943031949), (941839574, 941256382), (940068464, 939488105), (938304531, 937725932), (936546995, 935970567), (934795839, 934221953), (933051290, 932479790), (931313281, 930744072), (929581992, 929014547), (927856775, 927291790), (926138313, 925575048)]] :
    List (List (ℕ × ℕ))).getD i []).getD k (0,0)
private def wl (i k : ℕ) : ℚ := (weights i k).1 / (10^12:ℚ)
private def wr (i k : ℕ) : ℚ := (weights i k).2 / (10^12:ℚ)
private def wt (i k : ℕ) := wl i k + if k = 0 then 0 else wr i (k-1)
private def coeff (a b : ℚ) : ℚ :=
  let s := (0.499899 - (a+b))*11.49
  (⌊3.5621448359457 * Article169.BQ11.poly s / s * 10^10⌋ - 1 : ℤ) / (10^10:ℚ)
private def quad (i : ℕ) (f : ℚ → ℚ) := ∑ k ∈ range (steps+1), wt i k * f (pt i k)
private def rate (i j : ℕ) := 12.9023388 * quad i (fun a ↦ quad j (coeff a))
private theorem geometry : ∀ i ∈ range 8, pt i 0 = ed i ∧ pt i steps = ed (i+1) ∧
    wl i steps = 0 ∧ (∀ k ∈ range (steps+1), 0.08 ≤ pt i k ∧
      pt i k ≤ ed (i+1) ∧ pt i k ≤ 1 ∧ 0 ≤ wt i k) ∧
    ∀ k ∈ range steps, pt i k < pt i (k+1) ∧
      wl i k + wr i k + 2/10^12 ≤ Article169.BQ11.poly (pt i (k+1) / pt i k + 1) ∧
      (pt i (k+1) - pt i k) + 1/10^12 ≤ pt i k * wl i k + pt i (k+1) * wr i k := by
  decide +kernel


private def ker (x y : ℝ) := buchstabf cBuchstab ((0.499899 - (x+y))*11.49) - 1/10^10
private theorem positive (h : x+y ≤ 0.31) : 0 ≤ ker x y := by
  have hv : Article169.R66A14.certified 2.1 0 := by unfold Article169.R66A14.certified; decide +kernel
  have ht := Article169.R66A14.vertex hv
  norm_num at ht
  have hm := buchstabf_monotoneOn cBuchstab_pos (Set.mem_Ioi.mpr (by norm_num : (0:ℝ) < 2.1))
    (Set.mem_Ioi.mpr (show (0:ℝ) < (0.499899-(x+y))*11.49 by linarith only [h]))
    (by linarith only [h])
  unfold ker
  linarith only [ht,hm]

private theorem affine (hab : a < b) (hx : x+b ≤ 0.31) :
    ∃ m : ℝ, 0 ≤ m ∧ ker x a = ker x b + m*(b-a) ∧
      ∀ z, a ≤ z → z ≤ b → ker x b + m*(b-z) ≤ ker x z := by
  have hw := sub_pos.mpr hab
  have hs : 2 ≤ (0.499899-(x+b))*11.49 := by linarith only [hx]
  have hm : ker x b ≤ ker x a :=
    sub_le_sub (buchstabf_monotoneOn cBuchstab_pos (Set.mem_Ioi.mpr (by linarith only [hs]))
      (Set.mem_Ioi.mpr (by linarith only [hs,hab])) (by linarith only [hab])) le_rfl
  let m := (ker x a - ker x b)/(b-a)
  have he : ker x a = ker x b + m*(b-a) := by
    rw [show m*(b-a) = _ from div_mul_cancel₀ _ hw.ne']
    ring
  refine ⟨m, div_nonneg (sub_nonneg.mpr hm) hw.le,he,fun z hl hu ↦ ?_⟩
  have h := Article169.R66A14.chord hs hw (sub_nonneg.mpr hu)
    (sub_le_sub_left hl b) (fun t ↦ ker x b + m*t) (by ring) (by
      rintro t (rfl|rfl)
      · simp [ker]
      · rw [← he,show (0.499899-(x+b))*11.49 + (b-a)*11.49 = (0.499899-(x+a))*11.49 by ring]
        exact le_rfl)
  rw [show (0.499899-(x+b))*11.49 + (b-z)*11.49 = (0.499899-(x+z))*11.49 by ring] at h
  exact h

private theorem cell (hn : threshold ≤ N) (ha : 0.08 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hx : x+b ≤ 0.31) {u v : ℝ} (hL : u + v ≤ log (b/a) - 2/10^12)
    (hU : b-a + 1/10^12 ≤ a*u + b*v) :
    u*ker x a + v*ker x b ≤ ∑ p ∈ bl N a b, ker x (sz N p) * Z13.a p := by
  obtain ⟨m,hm,he,hf⟩ := affine hab hx
  have ha' : 0.01 ≤ a := by linarith only [ha]
  have hmass : u+v ≤ ∑ p ∈ bl N a b, Z13.a p :=
    hL.trans (BD11.interval_lower hn ha' hab.le hb)
  have hmoment : (∑ p ∈ bl N a b, sz N p * Z13.a p) ≤ a*u + b*v := by
    simpa only [V04.size,Z13.a,mul_one_div] using (Article169.R66A03.moment hn ha' hab.le).trans hU
  have hh := mul_le_mul_of_nonneg_left hmass (add_nonneg (positive hx)
    (mul_nonneg hm (by linarith only [ha,hab] : 0 ≤ b)))
  have ht := mul_le_mul_of_nonneg_left hmoment hm
  refine le_trans (le_of_eq ?_) ((sub_le_sub hh ht).trans ?_)
  · rw [he]; ring
  rw [mul_sum,mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun p hp ↦ ?_
  obtain ⟨hup,hlo⟩ := mem_sdiff.mp (mem_filter.mp hp).1
  obtain ⟨hu,hp'⟩ := mem_filter.mp hup
  have hl : Cut.z N a ≤ p := le_of_not_gt fun hl ↦ hlo (mem_filter.mpr ⟨mem_range.mpr hl,hp'⟩)
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  have hs : a ≤ sz N p ∧ sz N p ≤ b := by
    rw [V04.size,le_div_iff₀ (log_pos hN),div_le_iff₀ (log_pos hN),← log_rpow h0,← log_rpow h0]
    exact ⟨log_le_log (by positivity) (Nat.ceil_le.mp hl),
      log_le_log (by exact_mod_cast hp'.pos) (Nat.lt_ceil.mp (mem_range.mp hu)).le⟩
  have hp0 : 0 ≤ Z13.a p := one_div_nonneg.mpr (sub_nonneg.mpr (by exact_mod_cast hp'.one_le))
  exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right (hf _ hs.1 hs.2) hp0)

private def cum (N : ℕ) (x a : ℝ) := ∑ p ∈ primes (Cut.z N a),
  if ¬ p ∣ N then ker x (sz N p)*Z13.a p else 0
private theorem diff (hn : threshold ≤ N) (hab : a ≤ b) (x : ℝ) :
    (∑ p ∈ bl N a b, ker x (sz N p) * Z13.a p) = cum N x b - cum N x a := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  have hs : primes (Cut.z N a) ⊆ primes (Cut.z N b) :=
    Nat.primesBelow_mono (Nat.ceil_mono (rpow_le_rpow_of_exponent_le hN hab))
  unfold Article169.R66A03.block cum
  rw [sum_filter, sum_sdiff_eq_sub hs]

private theorem node (hi : i < 8) (hk : k ∈ range (steps+1)) :
    0.08 ≤ (pt i k:ℝ) ∧ (pt i k:ℝ) ≤ ed (i+1) ∧ (pt i k:ℝ) ≤ 1 ∧ 0 ≤ (wt i k:ℝ) := by
  obtain ⟨h1,h2,h3,h4⟩ := (geometry i (mem_range.mpr hi)).2.2.2.1 k hk
  exact ⟨by simpa using (Rat.cast_le (K:=ℝ)).mpr h1,Rat.cast_le.mpr h2,by exact_mod_cast h3,Rat.cast_nonneg.mpr h4⟩

private theorem oneCell (hn : threshold ≤ N) (hi : i < 8) (hx : x + (ed (i+1):ℝ) ≤ 0.31)
    (hk : k ∈ range steps) :
    (wl i k:ℝ)*ker x (pt i k) + (wr i k:ℝ)*ker x (pt i (k+1)) ≤
      cum N x (pt i (k+1)) - cum N x (pt i k) := by
  have ha := (node hi (k := k) (mem_range.mpr ((mem_range.mp hk).trans (Nat.lt_succ_self _)))).1
  have hb := node hi (k := k+1) (mem_range.mpr (Nat.succ_lt_succ (mem_range.mp hk)))
  obtain ⟨hab,hL,hU⟩ := (geometry i (mem_range.mpr hi)).2.2.2.2 k hk
  have hab' : (pt i k:ℝ) < pt i (k+1) := Rat.cast_lt.mpr hab
  rw [← diff hn hab'.le]
  refine cell hn ha hab' hb.2.2.1 (by linarith only [hx,hb.2.1]) ?_ ?_
  · have h1 : 2 ≤ ((pt i (k+1) / pt i k + 1 : ℚ) : ℝ) := by
      push_cast
      have h : 1 ≤ (pt i (k+1):ℝ) / pt i k :=
        (one_le_div (by linarith only [ha] : 0 < (pt i k:ℝ))).mpr hab'.le
      linarith only [h]
    have h := (Rat.cast_le (K:=ℝ)).mpr hL |>.trans (Article169.BQ11.poly_le h1)
    push_cast at h
    rw [add_sub_cancel_right] at h
    exact le_sub_iff_add_le.mpr h
  · have h := (Rat.cast_le (K:=ℝ)).mpr hU
    push_cast at h
    exact h

private def dot (i : ℕ) (f : ℝ → ℝ) := ∑ k ∈ range (steps+1), (wt i k:ℝ) * f (pt i k)
private theorem axis (hn : threshold ≤ N) (hi : i < 8) (hx : x + (ed (i+1):ℝ) ≤ 0.31) :
    dot i (ker x) ≤ ∑ p ∈ J12a.band N i, ker x (sz N p) * Z13.a p := by
  have h := sum_le_sum (s := range steps) fun k hk ↦ oneCell hn hi hx hk
  obtain ⟨h0,h1,h2,_⟩ := geometry i (mem_range.mpr hi)
  rw [sum_range_sub (fun k ↦ cum N x (pt i k)),h0,h1,sum_add_distrib] at h
  rw [BD11.band_eq hn (show i < 16 by omega)]
  change _ ≤ ∑ p ∈ bl N (Range52.edge i) (Range52.edge (i+1)), _
  rw [diff hn (BL09.endpoints (show i < 16 by omega)).2]
  refine le_trans (le_of_eq ?_) h
  unfold dot wt
  simp only [Rat.cast_add,add_mul,sum_add_distrib]
  congr 1
  · rw [sum_range_succ,h2,Rat.cast_zero,zero_mul,add_zero]
  · rw [sum_range_succ']
    simp


private theorem upper (hi : i < 8) (hp : p ∈ J12a.band N i) : sz N p ≤ ed (i+1) :=
  sub_nonneg.mp (Article169.R66A14.range_gap hi hp).1

open private Article169.R70A08.c_lower from R70A08
private def good (s v : ℚ) : Prop :=
  2 ≤ s ∧ s ≤ 4 ∧ v + 1/10^10 ≤ 3.5621448359457 * Article169.BQ11.poly s / s
private theorem sharp {s v : ℚ} (h : good s v) :
    (v : ℝ) ≤ buchstabf cBuchstab (s : ℝ) - 1/10^10 := by
  obtain ⟨hl,hu,hv⟩ := h
  have hl' : 2 ≤ (s:ℝ) := by exact_mod_cast hl
  have hu' : (s:ℝ) ≤ 4 := by exact_mod_cast hu
  have h' := (Rat.cast_le (K := ℝ)).mpr hv
  push_cast at h'
  rw [buchstabf_eq_on_2_4 _ hl' hu',le_sub_iff_add_le]
  refine h'.trans (div_le_div_of_nonneg_right ?_ (by linarith only [hl']))
  exact (mul_le_mul_of_nonneg_left (Article169.BQ11.poly_le hl')
    (by norm_num : (0:ℝ) ≤ 3.5621448359457)).trans
    (mul_le_mul_of_nonneg_right Article169.R70A08.c_lower (log_nonneg (by linarith only [hl'])))

private theorem vert {a b : ℚ} (ha : 0.08 ≤ (a:ℝ)) (hb : 0.08 ≤ (b:ℝ))
    (h : (a:ℝ)+b ≤ 0.31) : (coeff a b:ℝ) ≤ ker a b := by
  let s : ℚ := (0.499899-(a+b))*11.49
  have he : (s:ℝ) = (0.499899-((a:ℝ)+b))*11.49 := by unfold s; norm_num
  have ht : good s (coeff a b) := by
    refine ⟨?_,?_,?_⟩
    · have hl : 2 ≤ (s:ℝ) := by linarith only [he,h]
      exact_mod_cast hl
    · have hu : (s:ℝ) ≤ 4 := by linarith only [he,ha,hb]
      exact_mod_cast hu
    · let v := 3.5621448359457 * Article169.BQ11.poly s / s
      change ((↑(⌊v * 10^10⌋ - 1 : ℤ) : ℚ) / 10^10 + 1/10^10) ≤ v
      push_cast
      rw [← add_div,sub_add_cancel,div_le_iff₀ (by norm_num)]
      exact Int.floor_le _
  have hv := sharp ht
  rw [he] at hv
  exact hv

private def pairMass (N i j : ℕ) :=
  ∑ p ∈ J12a.band N i, ∑ q ∈ J12a.band N j,
    ker (sz N p) (sz N q) * Z13.a q * Z13.a p

private theorem rectangle (hn : threshold ≤ N) (hi : i < 8) (hj : j < 8)
    (hu : ed (i+1) + ed (j+1) ≤ 0.31) :
    (quad i (fun a ↦ quad j (coeff a)):ℝ) ≤ pairMass N i j := by
  have hh : (ed (i+1):ℝ) + ed (j+1) ≤ 0.31 := by
    have h := (Rat.cast_le (K:=ℝ)).mpr hu
    norm_num at h ⊢
    exact h
  have ha : (quad i (fun a ↦ quad j (coeff a)):ℝ) ≤
      dot i (fun a ↦ ∑ q ∈ J12a.band N j, ker a (sz N q)*Z13.a q) := by
    unfold quad dot
    push_cast
    refine sum_le_sum fun k hk ↦ ?_
    obtain ⟨h1,h2,_,h3⟩ := node hi hk
    apply mul_le_mul_of_nonneg_left _ h3
    refine le_trans ?_ (axis hn hj (add_le_add_left h2 _ |>.trans hh))
    refine sum_le_sum fun l hl ↦ ?_
    obtain ⟨h4,h5,_,h6⟩ := node hj hl
    exact mul_le_mul_of_nonneg_left (vert h1 h4 ((add_le_add h2 h5).trans hh)) h6
  refine ha.trans ?_
  unfold dot pairMass
  simp only [mul_sum]
  rw [sum_comm, sum_comm (s := J12a.band N i)]
  refine sum_le_sum fun q hq ↦ ?_
  have hq' := upper hj hq
  have ax := mul_le_mul_of_nonneg_right
    (axis hn hi (x := sz N q) (by linarith only [hh,hq'])) (Article169.R66A14.ap hq)
  unfold dot at ax
  rw [sum_mul,sum_mul] at ax
  refine le_trans (le_of_eq ?_) (ax.trans_eq ?_)
  · refine sum_congr rfl fun k _ ↦ ?_
    unfold ker
    rw [add_comm (pt i k:ℝ)]; ring
  · refine sum_congr rfl fun p _ ↦ ?_
    unfold ker
    rw [add_comm (sz N q)]; ring

open private Article169.BQ16.inject Article169.BQ16.keys Article169.BQ16.acts
  Article169.BQ16.apart Article169.BQ16.diag_eq Article169.BQ16.cross_eq from Route60.Q16
open private Article169.Next75A17.base Article169.Next75A17.base_id Article169.Next75A17.base_pos
  Article169.Next75A17.fee Article169.Next75A17.fee_bound Article169.Next75A17.crossTag
  Article169.Next75A17.digit Article169.Next75A17.same Article169.Next75A17.price
  Article169.Next75A17.price00 Article169.Next75A17.full Article169.Next75A17.price_loss
  Article169.Next75A17.together from Next75A17
local notation "base" => Article169.Next75A17.base
local notation "fee" => Article169.Next75A17.fee
local notation "digit" => Article169.Next75A17.digit
local notation "keys" => Article169.BQ16.keys
local notation "acts" => Article169.BQ16.acts

private theorem pair (hn : threshold ≤ N) (he : Even N)
    (hi : i < 8) (hj : j < 8) (hu : ed (i+1) + ed (j+1) ≤ 0.31)
    (hne : i ≠ j) (hp : p ∈ J12a.band N i) (hq : q ∈ J12a.band N j) :
    X N * (ker (sz N p) (sz N q) * Z13.a q * Z13.a p) ≤
      Ideal53.price false N (modulus {p,q}) ordinary (BE07.radius N {p,q}) (T09.X N) := by
  have hne' := Article169.BQ16.apart hne hp hq
  have hN : (0:ℝ) < N := by exact_mod_cast zero_lt_one.trans (above hn)
  have hm : (N:ℝ)^(sz N p + sz N q) = modulus {p,q} := by
    rw [rpow_add hN,Article169.R66A14.ps hn hp,Article169.R66A14.ps hn hq,modulus,prod_pair hne',Nat.cast_mul]
  have hh := (Rat.cast_le (K:=ℝ)).mpr hu
  norm_num at hh
  have hd := (Article169.R66A14.level hn hm rfl
    (by linarith only [hh,upper hi hp,upper hj hq])).2
  have hv : 1 / ((modulus {p,q}).totient:ℝ) = Z13.a p * Z13.a q := by
    have ht' : ∀ r ∈ ({p,q} : Finset ℕ), r.Prime := by
      simp [(Prime55.facts hn (mem_filter.mp hp).1).1,(Prime55.facts hn (mem_filter.mp hq).1).1]
    rw [← Z13.rho_eq ht',Y05.rho,prod_pair hne']
  have hf : ker (sz N p) (sz N q) ≤ Kernel53.factor false N ordinary (BE07.radius N {p,q}) := by
    simp only [ker,Kernel53.factor,Bool.false_eq_true,ite_false,hd]
    exact sub_le_sub le_rfl Article169.BP08.eps_le
  have hw := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf (Article169.R66A14.x0 he))
    (mul_nonneg (Article169.R66A14.ap hp) (Article169.R66A14.ap hq))
  refine le_trans (le_of_eq (by ring)) (hw.trans_eq ?_)
  rw [← hv]
  unfold Article169.R66A14.X Ideal53.price
  ring

private theorem off (hn : threshold ≤ N) (he : Even N)
    (hi : i < 8) (hj : j < 8) (hu : ed (i+1) + ed (j+1) ≤ 0.31)
    (hne : i ≠ j) (hs : keys N i j ⊆ Next75A17.rows N)
    {B : ℚ} (hB : B ≤ rate i j) :
    (B:ℝ) * base N - fee N (digit i + digit j) ≤ ∑ t ∈ keys N i j, acts N t := by
  have herr := Article169.Next75A17.fee_bound hs (Article169.Next75A17.crossTag N hne)
  have hm : (B:ℝ) * base N ≤ ∑ t ∈ keys N i j,
      Ideal53.price false N (modulus t) ordinary (BE07.radius N t) (T09.X N) := by
    have h := (Rat.cast_le (K:=ℝ)).mpr hB
    unfold rate at h
    rw [Rat.cast_mul,show ((12.9023388:ℚ):ℝ) = 12.9023388 by norm_num] at h
    refine (mul_le_mul_of_nonneg_right h (Article169.Next75A17.base_pos N he)).trans ?_
    rw [mul_right_comm,Article169.Next75A17.base_id,Article169.BQ16.keys,
      sum_image (Article169.BQ16.inject hne N),sum_product]
    refine (mul_le_mul_of_nonneg_left (rectangle hn hi hj hu) (Article169.R66A14.x0 he)).trans ?_
    unfold pairMass
    rw [mul_sum]
    refine sum_le_sum fun p hp ↦ ?_
    rw [mul_sum]
    exact sum_le_sum fun q hq ↦ pair hn he hi hj hu hne hp hq
  refine (sub_le_sub hm herr).trans ?_
  rw [← sum_sub_distrib]
  refine sum_le_sum fun t _ ↦ le_trans ?_
    (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary) (modulus t) (BE07.radius N t)).1
  rw [BG08.loss,sub_le_comm,abs_sub_comm]
  exact le_abs_self _


private theorem early (hn : threshold ≤ N) (he : Even N) (hi : i < 3) (hj : j < 3)
    (hu : ed (i+1) + ed (j+1) ≤ 0.31) (hne : i ≠ j) {B : ℚ} (hB : B ≤ rate i j) :
    (B:ℝ) * base N - fee N (digit i + digit j) ≤ BQ16.cross N i j := by
  rw [Article169.BQ16.cross_eq hi hj hne]
  refine off hn he (by omega) (by omega) hu hne ?_ hB
  intro t ht
  obtain ⟨⟨p,q⟩,hx,rfl⟩ := mem_image.mp ht
  obtain ⟨hp,hq⟩ := mem_product.mp hx
  apply mem_union_left
  refine mem_powersetCard.mpr ⟨?_,card_eq_two.mpr ⟨p,q,Article169.BQ16.apart hne hp hq,rfl⟩⟩
  intro r hr
  rcases mem_insert.mp hr with h | h
  · rw [h]; exact Article169.BQ11.early hi hp
  · rw [mem_singleton.mp h]; exact Article169.BQ11.early hj hq

private theorem tail (hn : threshold ≤ N) (he : Even N) (hl : 4 ≤ j) (hj : j < 8)
    (hu : ed (0+1) + ed (j+1) ≤ 0.31) {B : ℚ} (hB : B ≤ rate 0 j) :
    (B:ℝ) * base N - fee N (digit 0 + digit j) ≤ Anchor57.block N j := by
  have hne : 0 ≠ j := by omega
  have hs : keys N 0 j ⊆ Next75A17.rows N := by
    intro t ht
    refine mem_union_right _ (mem_biUnion.mpr ⟨j,mem_Ico.mpr ⟨hl,hj⟩,?_⟩)
    rw [Anchor57.bag,Article169.BQ11.product_eq N (by omega : 1 ≤ j)]
    exact ht
  refine (off hn he (by decide) hj hu hne hs hB).trans_eq ?_
  rw [Article169.BQ16.keys,sum_image (Article169.BQ16.inject hne N),Anchor57.block,
    Article169.BQ11.product_eq N (by omega : 1 ≤ j)]
  rfl

open private Article169.BQ08.D Article169.BQ08.arg Article169.BQ08.weight
  Article169.BQ08.delta Article169.BQ08.nonneg Article169.BQ08.point from Route60.Q08
open private Article169.BP17.size_bounds from Route59.P17
open private Article169.BN17.ap_nonneg from Route58.N17
open private Article169.Next75A17.band1 Article169.Next75A17.band2 from Next75A17

private theorem deficit (hn : threshold ≤ N) (hi : i < 3) :
    2 * (∑ t ∈ (J12a.band N i).powersetCard 2, Article169.BQ08.delta N t) ≤
      (BL09.width i:ℝ)^2 - pairMass N i i := by
  let S := J12a.band N i ×ˢ J12a.band N i
  let g := fun z : ℕ × ℕ ↦ ({z.1,z.2} : Finset ℕ)
  have hz : ∀ z ∈ S, 0 ≤ Article169.BQ08.weight N z := by
    rintro ⟨p,q⟩ hw
    obtain ⟨hp,hq⟩ := mem_product.mp hw
    have ep := Article169.BQ11.early hi hp
    have eq := Article169.BQ11.early hi hq
    exact mul_nonneg (mul_nonneg (Article169.BQ08.nonneg (Article169.BP17.size_bounds hn ep)
      (Article169.BP17.size_bounds hn eq)) (Article169.BN17.ap_nonneg eq))
      (Article169.BN17.ap_nonneg ep)
  rw [mul_sum]
  refine le_trans (b := ∑ t ∈ (J12a.band N i).powersetCard 2,
    ∑ z ∈ S with g z = t, Article169.BQ08.weight N z) (sum_le_sum ?_) ?_
  · intro t ht
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
    obtain ⟨p,q,hpq,rfl⟩ := card_eq_two.mp hc
    have hp := hs (mem_insert_self _ _)
    have hq := hs (mem_insert_of_mem (mem_singleton_self _))
    have sub : {(p,q),(q,p)} ⊆ S.filter (fun z ↦ g z = {p,q}) := by
      intro z hz'
      rcases mem_insert.mp hz' with rfl | hz'
      · exact mem_filter.mpr ⟨mem_product.mpr ⟨hp,hq⟩,rfl⟩
      · rw [mem_singleton.mp hz']
        exact mem_filter.mpr ⟨mem_product.mpr ⟨hq,hp⟩,pair_comm _ _⟩
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := Article169.BQ08.weight N) sub
      (fun z h _ ↦ hz z (mem_filter.mp h).1))
    rw [sum_pair (show (p,q) ≠ (q,p) by simp [hpq]), two_mul]
    refine add_le_add (Article169.BQ08.point hn (Article169.BQ11.early hi hp) (Article169.BQ11.early hi hq) hpq) ?_
    rw [pair_comm p q]
    exact Article169.BQ08.point hn (Article169.BQ11.early hi hq) (Article169.BQ11.early hi hp) hpq.symm
  · rw [sum_fiberwise_eq_sum_filter]
    refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun z h _ ↦ hz z h)).trans ?_

    have hm : (∑ p ∈ J12a.band N i, Z13.a p) ≤ (BL09.width i:ℝ) :=
      BL09.band_numeric hn (show i < 16 by omega)
    have hp : 0 ≤ ∑ p ∈ J12a.band N i, Z13.a p :=
      sum_nonneg fun _ hp ↦ Article169.R66A14.ap hp
    rw [le_sub_iff_add_le]
    refine le_trans ?_ (pow_le_pow_left₀ hp hm 2)
    unfold S pairMass
    rw [sum_product,← sum_add_distrib,sq,sum_mul]
    refine sum_le_sum fun p hp ↦ ?_
    rw [← sum_add_distrib,mul_sum]
    refine sum_le_sum fun q hq ↦ ?_
    simp only [Article169.BQ08.weight,Article169.BQ08.D,Article169.BQ08.arg,ker]
    linarith only [mul_nonneg (Article169.R66A14.ap hp) (Article169.R66A14.ap hq)]

private theorem diag (hn : threshold ≤ N) (he : Even N) (hi : i < 3)
    (hu : ed (i+1) + ed (i+1) ≤ 0.31) {L U B T : ℚ} (ht : T ≤ rate i i)
    (hm : (L:ℝ) ≤ Z10.layer (J12a.band N i) 2)
    (hu' : (BL09.width i ^ 2 - T / 12.9023388) / 2 ≤ U)
    (hc : 0 ≤ 0.9999999999 * L - U ∧ B ≤ 12.9023388 * (0.9999999999 * L - U)) :
    (B:ℝ) * base N - fee N (digit i + digit i) ≤ BQ16.diag N i := by
  rw [Article169.BQ16.diag_eq N hi]
  refine Article169.Next75A17.price hn he (Article169.Next75A17.same N i) ?_ hm ?_ hc
  · intro t ht
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
    exact mem_powersetCard.mpr ⟨fun _ hx ↦ Article169.BQ11.early hi (hs hx),hc⟩
  · have hr := rectangle hn (by omega : i < 8) (by omega : i < 8) hu
    have hT := (Rat.cast_le (K:=ℝ)).mpr ht
    have hU := (Rat.cast_le (K:=ℝ)).mpr hu'
    unfold rate at hT
    norm_num only [Rat.cast_mul,Rat.cast_pow,Rat.cast_sub,Rat.cast_div,
      Rat.cast_ofNat,Rat.cast_ofScientific] at hT hU
    linarith only [deficit hn hi,hr,hT,hU]

private theorem num04 : 0.11933442287124 ≤ rate 0 4 := by decide +kernel

private theorem num05 : 0.17173678805133 ≤ rate 0 5 := by decide +kernel

private theorem num06 : 0.15505466140255 ≤ rate 0 6 := by decide +kernel

private theorem num07 : 0.08126499582242 ≤ rate 0 7 := by decide +kernel

private theorem num01 : 0.28464320248783 ≤ rate 0 1 := by decide +kernel

private theorem num02 : 0.25006780387123 ≤ rate 0 2 := by decide +kernel

private theorem num12 : 0.16208220628262 ≤ rate 1 2 := by decide +kernel

private theorem num11 : 0.18764365771595 ≤ rate 1 1 := by decide +kernel

private theorem num22 : 0.13683314298588 ≤ rate 2 2 := by decide +kernel

private theorem new04 (hn : threshold ≤ N) (he : Even N) :
    0.11933442287124 * base N - fee N 14 ≤ Anchor57.block N 4 := by
  rw [show (0.11933442287124:ℝ) = ((0.11933442287124:ℚ):ℝ) by norm_num]
  exact tail (j := 4) hn he (by decide) (by decide) (by decide +kernel) num04

private theorem new05 (hn : threshold ≤ N) (he : Even N) :
    0.17173678805133 * base N - fee N 15 ≤ Anchor57.block N 5 := by
  rw [show (0.17173678805133:ℝ) = ((0.17173678805133:ℚ):ℝ) by norm_num]
  exact tail (j := 5) hn he (by decide) (by decide) (by decide +kernel) num05

private theorem new06 (hn : threshold ≤ N) (he : Even N) :
    0.15505466140255 * base N - fee N 16 ≤ Anchor57.block N 6 := by
  rw [show (0.15505466140255:ℝ) = ((0.15505466140255:ℚ):ℝ) by norm_num]
  exact tail (j := 6) hn he (by decide) (by decide) (by decide +kernel) num06

private theorem new07 (hn : threshold ≤ N) (he : Even N) :
    0.08126499582242 * base N - fee N 17 ≤ Anchor57.block N 7 := by
  rw [show (0.08126499582242:ℝ) = ((0.08126499582242:ℚ):ℝ) by norm_num]
  exact tail (j := 7) hn he (by decide) (by decide) (by decide +kernel) num07

private theorem new01 (hn : threshold ≤ N) (he : Even N) :
    0.28464320248783 * base N - fee N 1 ≤ BQ16.cross N 0 1 := by
  rw [show (0.28464320248783:ℝ) = ((0.28464320248783:ℚ):ℝ) by norm_num]
  exact early (i := 0) (j := 1) hn he (by decide) (by decide) (by decide +kernel) (by decide) num01

private theorem new02 (hn : threshold ≤ N) (he : Even N) :
    0.25006780387123 * base N - fee N 4 ≤ BQ16.cross N 0 2 := by
  rw [show (0.25006780387123:ℝ) = ((0.25006780387123:ℚ):ℝ) by norm_num]
  exact early (i := 0) (j := 2) hn he (by decide) (by decide) (by decide +kernel) (by decide) num02

private theorem new12 (hn : threshold ≤ N) (he : Even N) :
    0.16208220628262 * base N - fee N 5 ≤ BQ16.cross N 1 2 := by
  rw [show (0.16208220628262:ℝ) = ((0.16208220628262:ℚ):ℝ) by norm_num]
  exact early (i := 1) (j := 2) hn he (by decide) (by decide) (by decide +kernel) (by decide) num12

private theorem new11 (hn : threshold ≤ N) (he : Even N) :
    0.093821827532012 * base N - fee N 2 ≤ BQ16.diag N 1 := by
  rw [show (0.093821827532012:ℝ) = ((0.093821827532012:ℚ):ℝ) by norm_num]
  refine diag (i := 1) (B := 0.093821827532012) hn he (by decide) (by decide +kernel)
    (L := 0.0083664901118996969738252) (U := 0.0010947985994425316) num11 ?_ (by decide +kernel) (by decide +kernel)
  exact le_trans (by norm_num) (BD11.pair_lower hn (filter_subset _ _) (by norm_num)
    (Article169.Next75A17.band1 hn))

private theorem new22 (hn : threshold ≤ N) (he : Even N) :
    0.068416570977396 * base N - fee N 8 ≤ BQ16.diag N 2 := by
  rw [show (0.068416570977396:ℝ) = ((0.068416570977396:ℚ):ℝ) by norm_num]
  refine diag (i := 2) (B := 0.068416570977396) hn he (by decide) (by decide +kernel)
    (L := 0.0069912743741005131585207) (U := 0.0016886256026687488) num22 ?_ (by decide +kernel) (by decide +kernel)
  exact le_trans (by norm_num) (BD11.pair_lower hn (filter_subset _ _) (by norm_num)
    (Article169.Next75A17.band2 hn))

private theorem reserve (hn : threshold ≤ N) (he : Even N) :
    2.129756198733108315384 * Article169.Next75A17.base N - (1.8370622 * Article169.Next75A17.fee N 14 + 4.2307288 * Article169.Next75A17.fee N 15 +
      5.0943396 * Article169.Next75A17.fee N 16 + 4.8490566 * Article169.Next75A17.fee N 17) ≤ Tail74.reserve N := by
  unfold Tail74.reserve
  linarith only [new04 hn he, new05 hn he, new06 hn he, new07 hn he]



section Root
open Kernel53 Ideal53 Ux17 R70A12
open private Article169.R66A01.parameter Article169.R66A01.logarithm from R66A01
/- Use the same lower bound on twice exp γ for the root and every new vertex. -/
private theorem root_buch : 0.9997789179587 ≤ buchstabf cBuchstab 5.74383951 := by
  rw [buchstabf_eq_on_4_6 _ (by norm_num) (by norm_num)]
  exact le_trans (by norm_num)
    (mul_le_mul (div_le_div_of_nonneg_right Article169.R70A08.c_lower (by norm_num : (0:ℝ) ≤ 5.74383951))
      (add_le_add Article169.R66A01.logarithm R66A01.correction) (by norm_num) (div_nonneg cBuchstab_pos.le (by norm_num)))

private theorem root_factor (hn : threshold ≤ N) :
    0.999778917958 ≤ Kernel53.factor false N ordinary (R66A01.radius N) := by
  have he : 25000 * Mertens52.eps ≤ 1 / 10^14 := by
    rw [S12.preGen_error]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by decide : 14 ≤ 9995))
  simp only [Kernel53.factor, Bool.false_eq_true, ite_false, Article169.R66A01.parameter hn]
  linarith only [root_buch, he]

private theorem root_lower (hn : threshold ≤ N) (he : Even N) :
    0.999778917958 * (T09.X N * Q11.density (small N ordinary)) + markedErr N -
      1.00000000000001 * totalErr N ≤ Book52.sift N ordinary := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  have hi : 1 ∈ Wider51.slice N := by
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,Nat.le_floor ?_⟩,Nat.coprime_one_left _⟩
    rw [Nat.cast_one]
    exact one_le_rpow hN (by norm_num)
  have hj : |T04.err (realAP N) (T09.X N) 1| ≤ totalErr N :=
    single_le_sum (f := fun q ↦ |Ux17.E N q|) (fun _ _ ↦ abs_nonneg _) hi
  have hb : |T04.beta false N ordinary (R66A01.radius N)| ≤ 1 / 10^14 := by
    refine (Ux04.beta_small hn he le_rfl _).trans ?_
    exact (div_le_div_of_nonneg_left (by norm_num) (by positivity : (0:ℝ) < 10^15)
      (pow_le_pow_right₀ (by norm_num) (by decide : 15 ≤ 10000))).trans (by norm_num)
  have hk := mul_le_mul hb hj (abs_nonneg _) (by positivity)
  rw [← abs_mul] at hk
  have h := (abs_le.mp (root_tail hn)).1
  rw [center,T04.center,price,Nat.totient_one,Nat.cast_one,div_one] at h
  have hm := mul_le_mul_of_nonneg_right (root_factor hn)
    (mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le)
  linarith only [h,hm,(abs_le.mp hk).1,
    Test53.root hn he (by norm_num [ordinary] : 0 < ordinary) (R66A01.radius N)]

end Root

open Next75A17 (pairErr tripleErr pureErr cap)
open B76N17 (singleErr single_price joint_error)
set_option maxHeartbeats 30000000
open private Article169.Side75A17.side_explicit_local Article169.Side75A17.tri01_local
  Article169.Side75A17.tri10_local Article169.Side75A17.cube1_local Article169.Side75A17.tri12_local
  Article169.Side75A17.tri20_local Article169.Side75A17.tri21_local from Side75A17
private theorem shared (hn : threshold ≤ N) (he : Even N) :
    10.773594877588378431124400000 * Article169.Next75A17.base N +
      (12.623450869804518458411801056 / 3) * (T09.X N * Q11.density (small N ordinary)) +
      5.3207547 * Third58.refund N + 18 * R70A12.markedErr N - 14.8301887 * singleErr N +
      35.7946184 * (cap N - Base58.triples N) + 12.4425897 * pureErr N -
      18.00000000000018 * totalErr N - 11.6603773 * pairErr N - 17.1520237 * tripleErr N ≤ Budget64.S N := by
  have h00 : 0.01651472386280223624 * (T09.X N * Q11.density (small N ordinary)) -
      Article169.Next75A17.fee N 0 ≤ ∑ p ∈ V20.survivors N, ((Anchor57.start N p).card.choose 2 : ℝ) :=
    Article169.Next75A17.price00 hn he
  unfold cap Budget64.S
  rw [← BP16.ledger hn, R64A01.price hn]
  linarith only [Tail74.moments hn, reserve hn he, h00,
    new01 hn he, new02 hn he,
    new11 hn he, new12 hn he, new22 hn he,
    Article169.Side75A17.side_explicit_local hn he, Article169.Side75A17.tri01_local hn he, Article169.Side75A17.tri10_local hn he,
    Article169.Side75A17.cube1_local hn he, Article169.Side75A17.tri12_local hn he, Article169.Side75A17.tri20_local hn he, Article169.Side75A17.tri21_local hn he,
    root_lower hn he, single_price hn he, Article169.Next75A17.full hn he,
    Article169.Next75A17.price_loss N, Article169.Next75A17.together N]

/-- The separate charges expose both actual errors and the pure-triple credit. -/
theorem directional (hn : threshold ≤ N) (he : Even N) :
    65.064275524186349838 * (H N + 0.999999999999 * (H N / log N)) +
      5.3207547 * Third58.refund N + 18 * R70A12.markedErr N - 14.8301887 * singleErr N +
      35.7946184 * (cap N - Base58.triples N) + 12.4425897 * pureErr N -
      18.00000000000018 * totalErr N - 11.6603773 * pairErr N - 17.1520237 * tripleErr N ≤ Budget64.S N := by
  have h := shared hn he
  have hid := Article169.Next75A17.base_id N
  linarith only [h, hid, R71A08.base_tight hn he, P13.hpos (above hn),
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]


/-- A positive marked credit survives even after paying all three degrees.
The pure-triple term is the actual error on that slice. -/
theorem tradeoff (hn : threshold ≤ N) (he : Even N) :
    65.064275524186349838 * (H N + 0.999999999999 * (H N / log N)) +
      5.3207547 * Third58.refund N + 35.7946184 * (cap N - Base58.triples N) +
      12.4425897 * pureErr N + 5.4916464 * pairErr N + 2.321835 * singleErr N +
      0.847976299999828479763 * R70A12.markedErr N -
      18.00000000000018 * totalErr N ≤ Budget64.S N := by
  linarith only [directional hn he, joint_error hn he]

/-- Recover the costs saved when the worst-case pure slice is not saturated. -/
theorem rebates (hn : threshold ≤ N) (he : Even N) :
    65.064275524186349838 * (H N + 0.999999999999 * (H N / log N)) +
      5.3207547 * Third58.refund N + 28.8436751 * pairErr N + 25.6738637 * singleErr N +
      23.3520287 * (tripleErr N - pureErr N) +
      35.7946184 * (cap N + pureErr N - Base58.triples N) -
      18.00000000000018 * totalErr N - 22.504052400000405040524 * R70A12.markedErr N ≤
      Budget64.S N := by
  linarith only [directional hn he, joint_error hn he]

theorem baseline (hn : threshold ≤ N) (he : Even N) :
    65.064275524186349838 * (H N + 0.999999999999 * (H N / log N)) +
      5.3207547 * Third58.refund N + 28.8436751 * pairErr N + 25.6738637 * singleErr N -
      18.00000000000018 * totalErr N - 22.504052400000405040524 * R70A12.markedErr N ≤
      Budget64.S N := by
  obtain ⟨h,h'⟩ := Next75A17.pure_bounds hn he
  linarith only [rebates hn he, h', (le_max_right _ _).trans h]

theorem floor_bound (hn : threshold ≤ N) (he : Even N) :
    65.064275524186349838 * H N -
      40.504052400000585040524 * totalErr N ≤ Budget64.S N := by
  have hf : 0 ≤ Third58.refund N := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hp : 0 ≤ pairErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hs : 0 ≤ singleErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  linarith only [baseline hn he, R70A12.marked_le N, hf,hp,hs,
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]


/-- Only the actual triple excess beyond the main term incurs the higher cost.
All absolute errors of degree one and two contribute positively. -/
theorem actual (hn : threshold ≤ N) (he : Even N) :
    65.064275524186349838 * (H N + 0.999999999999 * (H N / log N)) +
      5.3207547 * Third58.refund N + 35.7946184 * max 0 (cap N - Base58.triples N) -
      22.50405240000018 * max 0 (Base58.triples N - cap N) +
      6.33962269999982 * pairErr N + 3.16981129999982 * singleErr N -
      18.00000000000018 * totalErr N ≤ Budget64.S N := by
  obtain ⟨h,h'⟩ := Next75A17.pure_bounds hn he
  have hm : 0 ≤ R70A12.markedErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have id : max 0 (cap N - Base58.triples N) - max 0 (Base58.triples N - cap N) =
      cap N - Base58.triples N := by
    rcases le_total (cap N) (Base58.triples N) with h|h
    · rw [max_eq_left (sub_nonpos.mpr h), max_eq_right (sub_nonneg.mpr h)]; ring
    · rw [max_eq_right (sub_nonneg.mpr h), max_eq_left (sub_nonpos.mpr h)]; ring
  linarith only [tradeoff hn he, joint_error hn he, h,h',hm,id]


/-- With the same inputs as Sieve76.lower. -/
theorem lower (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    65.064275524186349837 * H N < Budget64.S N := by
  linarith only [floor_bound hn he,Band55.small_error hn hb,P13.hpos (above hn)]

open Filter in
theorem eventual_lower : ∀ᶠ N : ℕ in atTop, Even N →
    65.064275524186349837 * H N < Budget64.S N := by
  filter_upwards [Prefix54.eventual,eventually_ge_atTop threshold] with N hb hn he
  exact lower hn he hb

#print axioms root_lower
#print axioms rectangle
#print axioms reserve
#print axioms directional
#print axioms actual
#print axioms floor_bound
#print axioms lower
#print axioms eventual_lower

end Article169.A77N17
