# Laser Control: a show programmer for cheap Bluetooth laser projectors

Program light shows for a low-cost **LightElf TD5322A** RGB laser projector from your Windows PC, instead of from the phone app. Put text, drawings and moving figures on a timeline, line them up with your music, and let the laser play along.

The program is standalone. It runs on your own computer, opens in an Edge or Chrome window, and talks to the laser over Bluetooth. No account and no cloud.

![Timeline with two songs, lyrics and figures](docs/timeline.png)

## What it does

- **Timeline editor.** Drag, cut, copy, paste, stretch and recolor blocks. Zoom in on the waveform and snap to the beat.
- **Music.** Add several songs, up to 60 minutes in total. Replace, remove or move each song. Tempo and song sections are detected automatically.
- **Karaoke text.** Load a `.lrc`, `.srt` or `.vtt` file next to your song, or tap along to set the times yourself.
- **Automatic show.** Generates a show from the music, which you can then adjust.
- **Live mode.** Trigger figures with your keyboard and change color, size, motion and speed while they run.
- **Text and drawing.** Type text, draw freehand, open an SVG, or pick from more than 2,000 icons.
- **New Year's Eve.** Ready-made countdown shows. Arm a show and it starts by itself, for example at 23:50, and reaches zero exactly at midnight.
- **English and Dutch interface.** Switch with the flags at the top.

![Live mode with party figures](docs/live.png)

## What you need

- A **LightElf TD5322A** laser. These are sold under many names; the phone app is called *LightElf*, and the Bluetooth name starts with `TD5322A`.
- Windows 10 or 11 with Bluetooth, and Edge or Chrome.
- [Python 3.11 or newer](https://www.python.org/downloads/).

**Supported hardware:** built and tested on *device type 1, version 2*. The program checks this when it connects and refuses other types. For device type 0, look at the [original project](https://github.com/amirldn/lightelf-td5322a-ble-laser-projector).

## Install and start

1. Click **Code > Download ZIP** and unpack it, or clone the repository.
2. Switch the laser on, and close the LightElf app on your phone. Only one device can be connected at a time.
3. Double-click **`start.bat`**. The first time, it installs what it needs.

Or start it by hand:

```
py -3 -m venv .venv
.venv\Scripts\python -m pip install -r requirements.txt
.venv\Scripts\python laser_control.py
```

The program opens on the **Settings** page and searches for your laser by itself. If it finds one, it connects and remembers it. If it finds several, you choose one from the list. You can make and edit shows without a laser too.

## Make your first show

1. Open **Make a show** and click **Choose music...**. You can select several songs, and their timing files, at once.
2. Click on the timeline to place the marker, then click an image below it. It appears at the marker.
3. Press **space** to play from the marker.
4. Click **Save**. Your shows stay on your own computer, in the folder `shows_eigen`.

## Count down to midnight

1. Open a countdown show, or your own show, and click **Arm for midnight...**.
2. Check where midnight falls on the timeline and which moment it should be. The window shows exactly when the show starts.
3. Click **Arm show**. Leave the program, the computer and the laser on, and switch off sleep mode.

Do a full rehearsal first: choose a moment 15 minutes from now instead of midnight.

## Good to know

- **Bluetooth is slow.** A detailed image takes about a second to send. Blocks that do not fit in time are skipped. They are marked red on the timeline, with a list that takes you to each one.
- **After a moving figure, allow some time.** Give moving blocks at least 4 seconds. The laser finishes a figure before it switches to text, so the program shortens figures just before a change.
- **The laser does not respond?** Close the phone app, unplug the laser for 30 seconds, and restart the program.
- **Text does not appear after a figure?** Run the test in **Settings > From motion to text** and choose the method that works on your laser.

## Safety

These projectors can damage eyes and are often sold without a reliable safety rating.

- Never aim at or across people, animals, vehicles or aircraft.
- Keep beams at least 3 meters above the floor, everywhere in the room.
- Never look into the beam, and never point a camera into it.
- **The Laser off button is not an emergency stop.** Bluetooth can fail. Keep the power plug within reach.
- Shows can flash quickly. Warn guests with photosensitive epilepsy.

You are responsible for following the local rules for laser shows.

## Credits

This project would not exist without the work of others.

- **[amirldn/lightelf-td5322a-ble-laser-projector](https://github.com/amirldn/lightelf-td5322a-ble-laser-projector)** (MIT). The foundation of this program: the laser library in `lightelf/`, the sequences and icons in `shows/`, and the figures and English countdown show in `figures.json`. Thank you!
- **[aderusha/lightelf_laser](https://github.com/aderusha/lightelf_laser)** (MIT). First worked out the protocol. Parts of `lightelf/`, the scrolling text code and the previews in `thumbs/` come from it. See [its license](lightelf/LICENSE-lightelf_laser).
- **[Lucide](https://lucide.dev)** (ISC). The searchable icons, converted to laser lines. See [the license](licenses/LUCIDE.txt).
- **Hershey fonts**, created by Dr. A. V. Hershey at the U.S. National Bureau of Standards. See [the notice](lightelf/fonts/NOTICE.md).

The program was written with the help of Claude, an AI assistant by Anthropic.

This project is not affiliated with the maker of the laser or the LightElf app. Music and lyrics are not included; use files you have the right to use.

## License

[MIT](LICENSE)
